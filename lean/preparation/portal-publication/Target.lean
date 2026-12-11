import Mathlib

open Matrix Kronecker
open scoped ComplexOrder

/-- Two-qubit matrices; row/column index `(Alice, Bob)`, ordered basis 00,01,10,11 (note, Eq. (1)). -/
abbrev QM4 := Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ
/-- Single-qubit matrices. -/
abbrev QM2 := Matrix (Fin 2) (Fin 2) ℂ

/-- Pauli matrices `σ_x, σ_y, σ_z` (note, Eq. (1)). -/
noncomputable def qsePauli : Fin 3 → QM2 :=
  ![!![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]

/-- Two-qubit density matrix: positive semidefinite with unit trace. -/
def qseIsState (ρ : QM4) : Prop := ρ.PosSemidef ∧ ρ.trace = 1

/-- Bob Bloch vector `b_j = tr(ρ (I ⊗ σ_j))`, Eq. (1). -/
noncomputable def qseB (ρ : QM4) (j : Fin 3) : ℝ := (ρ * ((1 : QM2) ⊗ₖ qsePauli j)).trace.re

/-- Euclidean length of a vector in `ℝ^3`. -/
noncomputable def qseNorm (v : Fin 3 → ℝ) : ℝ := Real.sqrt (∑ i, v i ^ 2)

/-- Alice marginal `η_A = tr_B η`. -/
def qsePtrB (X : QM4) : QM2 := fun i i' => ∑ j, X (i, j) (i', j)
/-- Bob marginal `tr_A X`. -/
def qsePtrA (X : QM4) : QM2 := fun j j' => ∑ i, X (i, j) (i, j')

/-- `Δ_B(X) = tr X² - tr (tr_A X)²` (note, Sec. 2), real part taken (it is real for
Hermitian `X`). -/
noncomputable def qseDeltaB (X : QM4) : ℝ :=
  ((X * X).trace - (qsePtrA X * qsePtrA X).trace).re

/-- Lemma 2: if `η` is a density matrix with `η_A = I/2` and Bob Bloch vector of length `c`,
then `η ≤ (1 - c/2) I₄` and `Δ_B(η) ≤ 1/2 - c`. -/
def wishpool_target_prop : Prop :=
  ∀ η : QM4, qseIsState η → qsePtrB η = (1 / 2 : ℂ) • (1 : QM2) →
    ((((1 - qseNorm (qseB η) / 2 : ℝ) : ℂ) • (1 : QM4)) - η).PosSemidef ∧
    qseDeltaB η ≤ 1 / 2 - qseNorm (qseB η)

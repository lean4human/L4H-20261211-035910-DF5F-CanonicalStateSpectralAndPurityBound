import Target

open Matrix Kronecker
open scoped ComplexOrder

lemma dfTraceA (X : QM4) : (qsePtrA X).trace = X.trace := by
  simp only [trace, diag_apply, qsePtrA, Fintype.sum_prod_type]
  rw [Finset.sum_comm]

lemma dfTraceB (X : QM4) : (qsePtrB X).trace = X.trace := by
  simp only [trace, diag_apply, qsePtrB, Fintype.sum_prod_type]

lemma dfPosA {X : QM4} (h : X.PosSemidef) : (qsePtrA X).PosSemidef := by
  have he : qsePtrA X = X.submatrix (Prod.mk 0) (Prod.mk 0) +
      X.submatrix (Prod.mk 1) (Prod.mk 1) := by
    ext i j
    simp [qsePtrA, Fin.sum_univ_two]
  rw [he]
  exact (h.submatrix _).add (h.submatrix _)

lemma dfPosB {X : QM4} (h : X.PosSemidef) : (qsePtrB X).PosSemidef := by
  have he : qsePtrB X = X.submatrix (fun i => (i, 0)) (fun i => (i, 0)) +
      X.submatrix (fun i => (i, 1)) (fun i => (i, 1)) := by
    ext i j
    simp [qsePtrB, Fin.sum_univ_two]
  rw [he]
  exact (h.submatrix _).add (h.submatrix _)

noncomputable def dfVec (M : QM2) : Fin 3 → ℝ :=
  ![(M 0 1).re + (M 1 0).re, (M 1 0).im - (M 0 1).im, (M 0 0).re - (M 1 1).re]

lemma dfBob (X : QM4) : qseB X = dfVec (qsePtrA X) := by
  funext j
  fin_cases j <;>
    simp [qseB, qsePauli, trace, mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      one_apply, dfVec, qsePtrA] <;> ring

lemma dfAddA (X Y : QM4) : qsePtrA (X + Y) = qsePtrA X + qsePtrA Y := by
  ext i j
  simp [qsePtrA, Finset.sum_add_distrib]

lemma dfAddB (X Y : QM4) : qsePtrB (X + Y) = qsePtrB X + qsePtrB Y := by
  ext i j
  simp [qsePtrB, Finset.sum_add_distrib]

lemma dfVecAdd (M N : QM2) : dfVec (M + N) = dfVec M + dfVec N := by
  funext j
  fin_cases j <;> simp [dfVec] <;> ring

lemma dfDiag {M : QM2} (h : M.IsHermitian) (i : Fin 2) : (M i i).im = 0 := by
  have e := congrArg Complex.im (h.apply i i)
  simp only [Complex.star_def, Complex.conj_im] at e
  linarith

lemma dfLength {M : QM2} (h : M.IsHermitian) :
    ∑ j, dfVec M j ^ 2 = M.trace.re ^ 2 - 4 * M.det.re := by
  have e : M 1 0 = star (M 0 1) := (h.apply 1 0).symm
  simp [dfVec, Fin.sum_univ_succ, trace, det_fin_two, e, dfDiag h,
    Complex.mul_re]
  ring

lemma dfBound {M : QM2} (h : M.PosSemidef) :
    ∑ j, dfVec M j ^ 2 ≤ M.trace.re ^ 2 := by
  rw [dfLength h.isHermitian]
  exact sub_le_self _ (mul_nonneg (by norm_num) (Complex.nonneg_iff.mp h.det_nonneg).1)

lemma dfPurity {M : QM2} (h : M.IsHermitian) :
    2 * (M * M).trace.re = M.trace.re ^ 2 + ∑ j, dfVec M j ^ 2 := by
  rw [dfLength h]
  simp [trace, mul_apply, Fin.sum_univ_two, det_fin_two, dfDiag h, Complex.mul_re]
  ring

lemma dfMarginalPurity {X : QM4} (h : qseIsState X) :
    2 * (qsePtrA X * qsePtrA X).trace.re = 1 + qseNorm (qseB X) ^ 2 := by
  rw [dfPurity (dfPosA h.1).isHermitian, dfTraceA, h.2, dfBob, qseNorm,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp

abbrev DFIndex := Fin 2 × Fin 2

lemma dfEqualDet {P : QM4} (v : DFIndex → ℂ) (a : ℂ)
    (hp : ∀ i j, P i j = v i * a * star (v j)) :
    (qsePtrA P).det = (qsePtrB P).det := by
  let V : QM2 := of fun i j => v (i, j)
  have hA : qsePtrA P = a • (Vᴴ * V)ᵀ := by
    apply Matrix.ext
    intro i j
    simp only [qsePtrA, hp, Matrix.smul_apply, smul_eq_mul, transpose_apply, mul_apply,
      conjTranspose_apply, V, of_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hB : qsePtrB P = a • (V * Vᴴ) := by
    apply Matrix.ext
    intro i j
    simp only [qsePtrB, hp, Matrix.smul_apply, smul_eq_mul, mul_apply,
      conjTranspose_apply, V, of_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hA, hB, det_smul, det_smul, det_transpose, det_mul, det_mul, mul_comm Vᴴ.det]

lemma dfVecEstimate (u v : Fin 3 → ℝ) (t : ℝ) (ht : 0 ≤ t)
    (hu : ∑ j, u j ^ 2 ≤ t ^ 2) (hv : ∑ j, v j ^ 2 ≤ t ^ 2) :
    qseNorm (u + v) ≤ 2 * t := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ ∑ j, (2 * u j ^ 2 + 2 * v j ^ 2) := by
      apply Finset.sum_le_sum
      intro j _
      rw [Pi.add_apply]
      nlinarith [sq_nonneg (u j - v j)]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      linarith

lemma dfRemainder {P R : QM4} (hp : P.PosSemidef) (hr : R.PosSemidef)
    (hd : (qsePtrA P).det = (qsePtrB P).det)
    (ha : qsePtrB (P + R) = (1 / 2 : ℂ) • (1 : QM2)) :
    qseNorm (qseB (P + R)) ≤ 2 * R.trace.re := by
  have hz : dfVec (qsePtrB P) + dfVec (qsePtrB R) = 0 := by
    rw [← dfVecAdd, ← dfAddB, ha]
    funext j
    fin_cases j <;> simp [dfVec, one_apply]
  rw [dfBob, dfAddA, dfVecAdd]
  apply dfVecEstimate _ _ _ (Complex.nonneg_iff.mp hr.trace_nonneg).1
  · rw [dfLength (dfPosA hp).isHermitian, hd, dfTraceA, ← dfTraceB P,
      ← dfLength (dfPosB hp).isHermitian, eq_neg_of_add_eq_zero_left hz]
    simpa only [Pi.neg_apply, neg_sq, dfTraceB] using dfBound (dfPosB hr)
  · simpa only [dfTraceA] using dfBound (dfPosA hr)

noncomputable def dfSpectral (U : unitary QM4) (f : DFIndex → ℝ) : QM4 :=
  Unitary.conjStarAlgAut ℂ QM4 U (diagonal fun i => (f i : ℂ))

lemma dfSpectralPos (U : unitary QM4) {f : DFIndex → ℝ} (hf : ∀ i, 0 ≤ f i) :
    (dfSpectral U f).PosSemidef := by
  rw [dfSpectral, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]
  apply PosSemidef.mul_mul_conjTranspose_same
  exact posSemidef_diagonal_iff.mpr fun i => Complex.nonneg_iff.mpr ⟨hf i, rfl⟩

lemma dfSpectralTrace (U : unitary QM4) (f : DFIndex → ℝ) :
    (dfSpectral U f).trace.re = ∑ i, f i := by
  rw [dfSpectral, Unitary.conjStarAlgAut_apply, trace_mul_cycle,
    Unitary.coe_star_mul_self, one_mul, trace_diagonal, Complex.re_sum]
  simp

lemma dfSpectralSquare (U : unitary QM4) (f : DFIndex → ℝ) :
    (dfSpectral U f * dfSpectral U f).trace.re = ∑ i, f i ^ 2 := by
  rw [← dfSpectralTrace U (fun i => f i ^ 2)]
  simp only [dfSpectral, ← map_mul, diagonal_mul_diagonal, Complex.ofReal_mul, sq]

lemma dfSpectralSub (U : unitary QM4) (f g : DFIndex → ℝ) :
    dfSpectral U f - dfSpectral U g = dfSpectral U (fun i => f i - g i) := by
  simp only [dfSpectral, ← map_sub, diagonal_sub, Complex.ofReal_sub]

lemma dfSpectralLe (U : unitary QM4) {f : DFIndex → ℝ} {L : ℝ} (hl : ∀ i, f i ≤ L) :
    ((L : ℂ) • (1 : QM4) - dfSpectral U f).PosSemidef := by
  have he : (L : ℂ) • (1 : QM4) = dfSpectral U (fun _ => L) := by
    have hh : diagonal (fun _ : DFIndex => (L : ℂ)) = (L : ℂ) • (1 : QM4) := by
      apply Matrix.ext
      intro i j
      by_cases h : i = j <;> simp [one_apply, h]
    rw [dfSpectral, hh, map_smul, map_one]
  rw [he, dfSpectralSub]
  exact dfSpectralPos U fun i => sub_nonneg.mpr (hl i)

lemma dfSingle (U : unitary QM4) (k : DFIndex) (x : ℝ) (i j : DFIndex) :
    dfSpectral U (fun l => if l = k then x else 0) i j =
      (U : QM4) i k * (x : ℂ) * star ((U : QM4) j k) := by
  rw [dfSpectral, Unitary.conjStarAlgAut_apply, mul_apply, Finset.sum_eq_single k]
  · simp [mul_diagonal]
  · intro l _ hl
    simp [mul_diagonal, hl]
  · simp

lemma dfEigenBound (U : unitary QM4) (f : DFIndex → ℝ) (hf : ∀ i, 0 ≤ f i)
    (ht : (dfSpectral U f).trace = 1)
    (ha : qsePtrB (dfSpectral U f) = (1 / 2 : ℂ) • (1 : QM2)) (k : DFIndex) :
    f k ≤ 1 - qseNorm (qseB (dfSpectral U f)) / 2 := by
  let g := fun l : DFIndex => if l = k then f k else 0
  let P := dfSpectral U g
  let R := dfSpectral U f - P
  have hp : P.PosSemidef := dfSpectralPos U (f := g) fun l => by
    dsimp [g]
    split
    · exact hf k
    · exact le_rfl
  have hr : R.PosSemidef := by
    unfold R P
    rw [dfSpectralSub]
    apply dfSpectralPos
    intro l
    by_cases h : l = k
    · simp [g, h]
    · simp [g, h, hf l]
  have he : P + R = dfSpectral U f := by unfold R; abel
  have hd : (qsePtrA P).det = (qsePtrB P).det :=
    dfEqualDet (fun i => (U : QM4) i k) (f k) (dfSingle U k (f k))
  have hb := dfRemainder hp hr hd (by rw [he, ha])
  have hpt : P.trace.re = f k := by
    rw [show P = dfSpectral U g from rfl, dfSpectralTrace]
    simp [g]
  rw [he, show R = dfSpectral U f - P from rfl, trace_sub, ht,
    Complex.sub_re, Complex.one_re, hpt] at hb
  linarith

lemma dfSumSquares (f : DFIndex → ℝ) (L : ℝ) (hf : ∀ i, 0 ≤ f i)
    (hs : ∑ i, f i = 1) (hl : ∀ i, f i ≤ L) :
    ∑ i, f i ^ 2 ≤ L ^ 2 + (1 - L) ^ 2 := by
  by_cases h : ∀ i, f i ≤ 1 / 2
  · calc
      _ ≤ ∑ i, (1 / 2 : ℝ) * f i := by
        apply Finset.sum_le_sum
        intro i _
        rw [sq]
        exact mul_le_mul_of_nonneg_right (h i) (hf i)
      _ ≤ _ := by
        rw [← Finset.mul_sum, hs]
        nlinarith [sq_nonneg (L - 1 / 2)]
  push Not at h
  obtain ⟨k, hk⟩ := h
  have he : ∑ i ∈ Finset.univ.erase k, f i = 1 - f k := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ k), hs]
  rw [← Finset.add_sum_erase _ (fun i => f i ^ 2) (Finset.mem_univ k)]
  calc
    _ ≤ f k ^ 2 + (∑ i ∈ Finset.univ.erase k, f i) ^ 2 :=
      add_le_add_right (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => hf i) _
    _ ≤ _ := by
      rw [he]
      nlinarith [mul_nonneg (sub_nonneg.mpr (hl k)) (show 0 ≤ L + f k - 1 by linarith [hl k])]

theorem wishpool_solution : wishpool_target_prop := by
  intro X hx ha
  let U := hx.1.isHermitian.eigenvectorUnitary
  let f := hx.1.isHermitian.eigenvalues
  have hX : X = dfSpectral U f := hx.1.isHermitian.spectral_theorem
  have hf : ∀ i, 0 ≤ f i := hx.1.eigenvalues_nonneg
  have ht : (dfSpectral U f).trace = 1 := hX ▸ hx.2
  have hs : ∑ i, f i = 1 := by rw [← dfSpectralTrace U, ht, Complex.one_re]
  have hl : ∀ i, f i ≤ 1 - qseNorm (qseB X) / 2 := by
    have hb := dfEigenBound U f hf ht (by rw [← hX]; exact ha)
    rw [← hX] at hb
    exact hb
  constructor
  · have hm := dfSpectralLe U hl
    rw [← hX] at hm
    exact hm
  · have hp : (X * X).trace.re = ∑ i, f i ^ 2 := by
      exact (congrArg (fun Y : QM4 => (Y * Y).trace.re) hX).trans (dfSpectralSquare U f)
    rw [qseDeltaB, Complex.sub_re, hp]
    linarith only [dfSumSquares f _ hf hs hl, dfMarginalPurity hx]

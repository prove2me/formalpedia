-- Prove2me | Theorems.hex_b2.hex_0f.Thm_QCatCVQC_lemma_12
-- name    : QCatCVQC.lemma_12
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:33:19.24652+00:00
-- url     : https://prove2.me/theorems/b20f56f4-4daf-56bd-a87b-049ef97dce48
-- title:
--   Lemma 12 — eigendecomposition of $\Pi_B\Pi_A\Pi_B$
-- statement:
--   Let $\Pi_A,\Pi_B$ be Hermitian projectors with Jordan decomposition $\mathcal H=\bigoplus_jS_j$. Then
--
--   $$\Pi_B\Pi_A\Pi_B=\sum_jp_j\,|\mathrm{jor}^B_{j,1}\rangle\langle\mathrm{jor}^B_{j,1}|,\qquad p_j=|\langle\mathrm{jor}^B_{j,1}|\mathrm{jor}^A_{j,1}\rangle|^2.$$
--
--   Differences from the source:
--   - reading: the sum over all Jordan blocks j → two-dimensional blocks as printed; a one-dimensional block contributes |v_j⟩⟨v_j| exactly when both projectors act as the identity on it; reason: on a one-dimensional block |jor_{j,1}⟩ exists only where the projector is the identity
--   - encoding: the Jordan decomposition of Lemma 11 → JordanData: orthonormal block bases with the stated actions; reason: Lemma 11 is quoted; the data is its conclusion
-- source:
--   Kalai, Khurana, Raizes, How to Classically Verify a Quantum Cat without Killing it, arXiv:2602.09282v2, p. 76 (PDF 79), Lemma 12

import Mathlib
import Definitions.hex_e8.hex_02.Def_QCatCVQC_Repair_Defs

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

namespace QCatCVQC

open QAlgorithms.Complexity QiOPoQ QAdvFew.PoQOracle

/-- **Lemma 12** (arXiv:2602.09282v2, p. 76, PDF 79). Let `Π_A`, `Π_B` be Hermitian projectors and
`H = ⊕_j S_j` their Jordan decomposition. Then `Π_B Π_A Π_B = Σ_j p_j |jor^B_{j,1}⟩⟨jor^B_{j,1}|` with
`p_j = |⟨jor^B_{j,1}|jor^A_{j,1}⟩|²`.

On a one-dimensional block (where `|jor_{j,1}⟩` exists only if the projector acts as the identity) the
term is `|v_j⟩⟨v_j|` exactly when both `Π_A` and `Π_B` act as the identity there, and absent otherwise. -/
theorem lemma_12 {ι : Type} [Fintype ι] [DecidableEq ι] (PA PB : Matrix ι ι ℂ)
    (hA : IsProjector PA) (hB : IsProjector PB) (Jd : JordanData PA PB) :
    PB * PA * PB =
      (letI := Jd.f2; ∑ j : Jd.J2, ((‖star (Jd.b1 j) ⬝ᵥ Jd.a1 j‖ ^ 2 : ℝ) : ℂ) • proj (Jd.b1 j)) +
      (letI := Jd.f1; ∑ j : Jd.J1, if Jd.aOne j = true ∧ Jd.bOne j = true then proj (Jd.v j) else 0) := by sorry

end QCatCVQC

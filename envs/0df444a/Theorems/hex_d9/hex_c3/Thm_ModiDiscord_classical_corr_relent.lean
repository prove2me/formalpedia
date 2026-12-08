-- Prove2me | Theorems.hex_d9.hex_c3.Thm_ModiDiscord_classical_corr_relent
-- name    : ModiDiscord.classical_corr_relent
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:38:32.105404+00:00
-- url     : https://prove2.me/theorems/d9c3b037-26d4-54ab-b76e-d9107a278729
-- title:
--   Sec. III.B — classical correlations of a projective measurement as the mutual information $I(\chi)=S(\chi\|\pi_\chi)$ of the measured state
-- statement:
--   For every finite-dimensional state $\rho_{AB}$ and every complete rank-one projective measurement $\{\Pi_a\}$ of $A$, the post-measurement state is $\chi=\sum_ap_a\Pi_a\otimes\rho_{B|a}$, and
--   $$S(B)-\sum_ap_aS(\rho_{B|a})=I(\chi)=S(\chi\|\pi_\chi),\qquad\pi_\chi=\chi_A\otimes\chi_B.$$
--
--   Differences from the source:
--   - encoding: S(χ‖π_χ) a real number → the published qRelEntropy in EReal (+∞ off support), compared with the real I(χ) cast to EReal; reason: the support of χ lies in that of χ_A ⊗ χ_B, so the value is finite; same instances
-- source:
--   Modi, Brodutch, Cable, Paterek, Vedral, The classical-quantum boundary for correlations: discord and related measures, arXiv:1112.6238v3, Sec. III.B (classical correlations as I(χ)), p. 17

import Definitions.hex_76.hex_1e.Def_ModiDiscord_Distance

open scoped ComplexConjugate ComplexOrder Kronecker Matrix

namespace ModiDiscord

/-- **Classical correlations as the mutual information of the measured state** (Modi et al.,
arXiv:1112.6238v3, Sec. III.B, p. 17). For every finite-dimensional state `ρ_AB` and every complete
rank-one projective measurement `{Π_a}` of `A`, the post-measurement state is
`χ = Σ_a p_a Π_a ⊗ ρ_{B|a}`, and `S(B) − Σ_a p_a S(ρ_{B|a}) = I(χ) = S(χ ‖ π_χ)` with
`π_χ = χ_A ⊗ χ_B` the product of its marginals. -/
theorem classical_corr_relent {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ) (e : OrthonormalBasis A ℂ (EuclideanSpace ℂ A)) :
    dephaseA e ρ = ∑ a, (probA ρ (basisProj e a) : ℂ) •
        (basisProj e a ⊗ₖ condStateB ρ (basisProj e a)) ∧
    QAlgorithms.vnEntropy (QAlgorithms.traceLeft ρ) - measCondEntropy ρ (basisProj e) =
        DattaDiscord.mutualInfo (dephaseA e ρ) ∧
    ((DattaDiscord.mutualInfo (dephaseA e ρ) : ℝ) : EReal) =
        WildeQIT.QMemory.qRelEntropy (dephaseA e ρ) (QAlgorithms.traceRight (dephaseA e ρ) ⊗ₖ
          QAlgorithms.traceLeft (dephaseA e ρ)) := by sorry

end ModiDiscord

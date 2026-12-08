-- Prove2me | Theorems.hex_72.hex_f6.Thm_ModiDiscord_correlated_measurement
-- name    : ModiDiscord.correlated_measurement
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:43:13.030203+00:00
-- url     : https://prove2.me/theorems/72f6afde-5606-5b40-93c6-441bcc7d6cb1
-- title:
--   Sec. III.F.1 — every correlated state has local projective measurements with correlated outcomes, so the classical part of symmetric discord is positive
-- statement:
--   For every finite-dimensional state with $\rho_{AB}\ne\rho_A\otimes\rho_B$ there are complete rank-one projective measurements $\{\Pi_a\}$ of $A$ and $\{\Pi_b\}$ of $B$ with $p_{ab}\ne p_ap_b$ for some $a,b$, so their outcome mutual information $I(a:b)$ is positive; hence $\max_{E_a\otimes E_b}I(a:b)>0$ (the classical part of symmetric discord, Eq. (25)).
--
--   Differences from the source: none.
-- source:
--   Modi, Brodutch, Cable, Paterek, Vedral, The classical-quantum boundary for correlations: discord and related measures, arXiv:1112.6238v3, Sec. III.F.1, p. 23

import Definitions.hex_4f.hex_5c.Def_ModiDiscord_Measurements

open scoped ComplexConjugate ComplexOrder Kronecker Matrix

namespace ModiDiscord

/-- **Correlated states have correlated local measurements** (Modi et al., arXiv:1112.6238v3,
Sec. III.F.1, p. 23). For every finite-dimensional state with `ρ_AB ≠ ρ_A ⊗ ρ_B` there are complete
rank-one projective measurements of `A` and of `B` whose outcomes are correlated
(`p_ab ≠ p_a p_b` for some `a, b`, so `I(a:b) > 0`); hence the classical part of symmetric
discord, `max_{E_a ⊗ E_b} I(a:b)`, is positive. -/
theorem correlated_measurement {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ)
    (hcorr : ρ ≠ QAlgorithms.traceRight ρ ⊗ₖ QAlgorithms.traceLeft ρ) :
    (∃ (e : OrthonormalBasis A ℂ (EuclideanSpace ℂ A)) (f : OrthonormalBasis B ℂ (EuclideanSpace ℂ B)) (a : A) (b : B),
        jointProb ρ (basisProj e) (basisProj f) (a, b) ≠
          (∑ b', jointProb ρ (basisProj e) (basisProj f) (a, b')) *
            (∑ a', jointProb ρ (basisProj e) (basisProj f) (a', b)) ∧
        0 < outcomeMI ρ (basisProj e) (basisProj f)) ∧
    0 < symClassicalCorr ρ := by sorry

end ModiDiscord

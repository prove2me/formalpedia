-- Prove2me | Theorems.hex_6b.hex_8d.Thm_IncentInfoAcq_mlrp_iff_both_elasticity_conditions
-- name    : IncentInfoAcq.mlrp_iff_both_elasticity_conditions
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:59:26.961486+00:00
-- url     : https://prove2.me/theorems/6b8d32ce-3390-5a8a-bf8d-e4dd55af3d66
-- title:
--   MLRP is the intersection of the two elasticity conditions (Section 6) — both conditions iff $\eta$ increasing iff MLRP
-- statement:
--   Increasing elasticity above 1 together with increasing elasticity below 1 holds exactly when $\eta$ is weakly increasing on $(0,\infty)$ (since $\eta = \min\{\eta,1\} + \max\{\eta,1\} - 1$), and by Lemma 1 global increasing elasticity is equivalent to MLRP: for all $0 \le x_1 \le x_2$, the ratio $\phi(x_1;0,\lambda)/\phi(x_2;0,\lambda)$ is weakly increasing in $\lambda$ over the precisions $\lambda > 0$ with $\varphi(\lambda x_2) > 0$.
--
--   Differences from the source:
--   - encoding: MLRP: φ(x1; 0, λ)/φ(x2; 0, λ) increases in λ for 0 ≤ x1 ≤ x2 → monotone on {λ > 0 | ϕ(λx2) > 0}; reason: the ratio is defined only where ϕ(λx2) > 0 (Lemma 1's support); this excludes only undefined cases
--   - encoding: η(x) = −xϕ′(x)/ϕ(x) for x > 0, η(x) = +∞ where ϕ(x) = 0 (Definition 1) → eta ϕ : ℝ → EReal, ⊤ where ϕ = 0, so η(0) = 0; reason: extended-real values as in Definition 1; η(0) = 0 is Appendix D's convention (p. 58) and the formula's value since ϕ(0) > 0
-- source:
--   F. Wu, Incentivizing Information Acquisition, arXiv:2410.13978v5, Section 6, Figure 8 caption, p. 28, and p. 29

import Mathlib
import Definitions.hex_2b.hex_8f.Def_IncentInfoAcq_SignalDensity
import Definitions.hex_58.hex_7d.Def_IncentInfoAcq_Elasticity

namespace IncentInfoAcq

/-- **MLRP is the intersection of the two elasticity conditions** (arXiv:2410.13978v5, Section 6,
Figure 8 caption p. 28 and text p. 29). (a) Increasing elasticity above 1 together with increasing
elasticity below 1 is exactly global weak monotonicity of `η`; (b) by Lemma 1, global increasing
elasticity is equivalent to MLRP of the location-scale family: for all `0 ≤ x₁ ≤ x₂`, the ratio
`φ(x₁; 0, λ)/φ(x₂; 0, λ)` increases in `λ`.

**Formalization Note** The MLRP ratio is taken over the precisions `λ > 0` with `ϕ(λx₂) > 0`, where
it is defined (Lemma 1's support convention). -/
theorem mlrp_iff_both_elasticity_conditions (ϕ : ℝ → ℝ) (hϕ : IsSignalDensity ϕ) :
    (IncreasingElasticityAbove ϕ 1 ∧ IncreasingElasticityBelow ϕ ↔ MonotoneOn (eta ϕ) (Set.Ioi 0)) ∧
    (MonotoneOn (eta ϕ) (Set.Ioi 0) ↔
      ∀ x1 x2 : ℝ, 0 ≤ x1 → x1 ≤ x2 →
        MonotoneOn (fun lam => sigDens ϕ x1 0 lam / sigDens ϕ x2 0 lam)
          {lam | 0 < lam ∧ 0 < ϕ (lam * x2)}) := by sorry

end IncentInfoAcq

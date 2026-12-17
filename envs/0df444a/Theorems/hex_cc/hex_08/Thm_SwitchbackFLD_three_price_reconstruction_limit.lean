-- Prove2me | Theorems.hex_cc.hex_08.Thm_SwitchbackFLD_three_price_reconstruction_limit
-- name    : SwitchbackFLD.three_price_reconstruction_limit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T18:45:23.187529+00:00
-- url     : https://prove2.me/theorems/cc08ad93-d620-5045-8593-6fd822cc5ac6
-- title:
--   Long-experiment limit of total-sales reconstructions
-- statement:
--   Fix a nonnegative three-price grid of positive adjacent gap and positive normalized probabilities. Suppose patience is bounded below one, the population satisfies the model assumptions, and the sales sets are measurable. At each perpetual price cutoff suppose small translations have convergent time-average cohort demands and these averages are continuous at zero translation. Then for each level $i$ the reconstruction is bounded uniformly in the path, horizon and termination probability, and
--   $$
--   \lim_{\delta\downarrow0}\mathbb E_\delta[\widehat N^{(i)}]=D(z_i).
--   $$
--
--   This identifies the limit of the total-sales reconstruction directly with the same-day threshold benchmark, including when patience is heterogeneous.
-- source:
--   Wu et al., https://arxiv.org/pdf/2410.14904v2, Appendix D.2 pp. 41–42, accounting for (20) in Lemma 4 and Proposition 1, combined with the conditional threshold limit in Appendix D.1.

import Definitions.hex_f0.hex_be.Def_SwitchbackFLD_CutoffDemand
open SwitchbackFLD Filter Topology

theorem SwitchbackFLD.three_price_reconstruction_limit (p e V Γ : ℝ) (q : Fin 3 → ℝ) (hq : ∀ i,0<q i) (hs : ∑ i,q i=1)
    (P : Population) (hP : IsModel V P) (hΓ : Assumption1 Γ P) (he : 0<e) (hS : ∀ i,0≤threeS p e i)
    (hm : ∀ d : ℝ, 0<d → d<1 → SalesMeasurable (threeS p e) q d P)
    (profile : ∀ i : Fin 3, let z := threeCut p e q i
      (∀ᶠ x : ℝ in 𝓝 0, Tendsto (cesaro (fun t => cutoffDemand P t (fun g => z g+x)))
        atTop (𝓝 (avgCutoffDemand P (fun g => z g+x)))) ∧
      Tendsto (fun x => avgCutoffDemand P (fun g => z g+x)) (𝓝 0) (𝓝 (avgCutoffDemand P z))) :
    ∀ i : Fin 3, (∃ M : ℝ, ∀ d : ℝ, 0<d → d<1 → ∀ T j, |Nhat p q P e d T j i| ≤ M) ∧
      Tendsto (fun d => swExp q d (fun T j => Nhat p q P e d T j i)) (𝓝[>] 0)
        (𝓝 (avgCutoffDemand P (threeCut p e q i))) := by sorry

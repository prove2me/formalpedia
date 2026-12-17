-- Prove2me | Theorems.hex_ad.hex_8d.Thm_SwitchbackFLD_three_price_average_cutoff_bias
-- name    : SwitchbackFLD.three_price_average_cutoff_bias
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T18:44:10.834615+00:00
-- url     : https://prove2.me/theorems/ad8d531b-c2d3-5ce6-80f0-a300a98c1ba5
-- title:
--   Uniform bias of the three-price cutoff-demand benchmark
-- statement:
--   In the class of Theorem 5, let $z_i(\gamma)$ be the perpetual purchase cutoffs and let $D(z)$ denote time-averaged cutoff demand. There are common positive constants $C$ and $r_0$ such that for every gap $0<e<r_0$ the grid is nonnegative, the Cesàro limits exist for all sufficiently small translations of each cutoff, and these limits are continuous at zero translation. Moreover
--   $$
--   |C_e(D(z_0),D(z_1),D(z_2))-D\,'(p^*)|\le C e .
--   $$
--
--   Here $C_e$ denotes the estimator’s linear combination (19). The stability under translations accounts for the small finite-termination perturbations to each purchase cutoff.
-- source:
--   Wu et al., https://arxiv.org/pdf/2410.14904v2, Appendix D.1 pp. 38–41, conditional expansion and averaging for Theorem 4, with the continuity of cutoff demand used in Lemma 4.

import Definitions.hex_f0.hex_be.Def_SwitchbackFLD_CutoffDemand
open SwitchbackFLD Filter Topology

theorem SwitchbackFLD.three_price_average_cutoff_bias (V Γ d0 ρ r H p : ℝ) (q : Fin 3 → ℝ) (hq : ∀ i, 0<q i)
    (hs : ∑ i,q i=1) (hp : 0<p) :
    ∃ C rad : ℝ, 0<C ∧ 0<rad ∧ ∀ (P : Population), InClass (threeS p) q V Γ d0 ρ r H p P →
      ∀ e : ℝ, 0<e → e<rad →
      (∀ i, 0≤threeS p e i) ∧
      (∀ i : Fin 3, let z := threeCut p e q i
        (∀ᶠ x : ℝ in 𝓝 0, Tendsto (cesaro (fun t => cutoffDemand P t (fun g => z g+x)))
          atTop (𝓝 (avgCutoffDemand P (fun g => z g+x)))) ∧
        Tendsto (fun x => avgCutoffDemand P (fun g => z g+x)) (𝓝 0) (𝓝 (avgCutoffDemand P z))) ∧
      |threeCombo q e (avgCutoffDemand P (threeCut p e q 0)) (avgCutoffDemand P (threeCut p e q 1))
        (avgCutoffDemand P (threeCut p e q 2)) - demandGradient P p| ≤ C*e := by sorry

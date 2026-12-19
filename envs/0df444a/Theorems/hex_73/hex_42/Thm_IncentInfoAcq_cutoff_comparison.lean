-- Prove2me | Theorems.hex_73.hex_42.Thm_IncentInfoAcq_cutoff_comparison
-- name    : IncentInfoAcq.cutoff_comparison
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:23:19.791018+00:00
-- url     : https://prove2.me/theorems/73420be0-86a4-512a-b519-5c30e5c66adf
-- title:
--   Increasing and decreasing differences on either side of the elasticity threshold
-- statement:
--   Let $0\le a\le b$ be two cutoffs and $0\le u\le v$ two precisions. Suppose elasticity is increasing above one and write $k=\eta^{-1}(1)$. With $D(\mu)=E(\mu;b)-E(\mu;a)$, the change in expected transfer on increasing the cutoff satisfies
--   $$vb\le k\implies D(u)\le D(v),\qquad ua\ge k\implies D(v)\le D(u).$$
--
--   These rectangle inequalities compare an agent's incentives before and after increasing the cutoff without any differentiability assumption on the cost.
-- source:
--   Fan Wu, Incentivizing Information Acquisition, https://arxiv.org/pdf/2410.13978v5, Appendix C pp. 48–49, Step 2, cases 1 and 2, finite differences of the mixed-partial inequalities.

import Definitions.hex_9f.hex_b1.Def_IncentInfoAcq_AgentProblem
import Definitions.hex_58.hex_7d.Def_IncentInfoAcq_Elasticity
open IncentInfoAcq MeasureTheory Set Filter Topology

theorem IncentInfoAcq.cutoff_comparison (ϕ : ℝ → ℝ) (hϕ : IsSignalDensity ϕ) (ha : IncreasingElasticityAbove ϕ 1)
    (a b u v : ℝ) (ha0 : 0 ≤ a) (hab : a ≤ b) (hu : 0 ≤ u) (huv : u ≤ v) :
    (v*b ≤ etaInv ϕ 1 →
      E ϕ u (cutoff b) - E ϕ u (cutoff a) ≤ E ϕ v (cutoff b) - E ϕ v (cutoff a)) ∧
    (etaInv ϕ 1 ≤ u*a →
      E ϕ v (cutoff b) - E ϕ v (cutoff a) ≤ E ϕ u (cutoff b) - E ϕ u (cutoff a)) := by sorry

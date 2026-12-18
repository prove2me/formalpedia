-- Prove2me | Theorems.hex_5c.hex_b9.Thm_FillingPositions_multiplier_nonneg
-- name    : FillingPositions.multiplier_nonneg
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T23:34:27.429704+00:00
-- url     : https://prove2.me/theorems/5cb9e9bd-03c4-564a-b983-a3c32c7de15d
-- title:
--   Nonnegative incentive multipliers under convex reciprocal CDF
-- statement:
--   For a full-support type distribution on the equally spaced grid, suppose the reciprocal cumulative distribution is convex on the grid. For every pair of reports the multiplier in the incentive decomposition satisfies $$\lambda_{i,j}\ge 0.$$ This permits a weighted sum of incentive inequalities to bound the total probability in the pooled lottery.
-- source:
--   Honarvar, Krysta and Tang, https://arxiv.org/pdf/2602.10428v1, Appendix A.2, pp. 29–30, equation (4) and footnote 40.

import Definitions.hex_80.hex_23.Def_FillingPositions_Analysis
import Definitions.hex_11.hex_12.Def_FillingPositions_GridConvexity
open FillingPositions Finset

theorem FillingPositions.multiplier_nonneg {N : ℕ} (hN : 2 ≤ N) (f : Fin N → ℝ) (hf : IsFullSupportPMF f)
    (hc : ConvexOnGrid (gridPt N) (fun i => 1 / cdf f i)) (i j : Fin N) :
    0 ≤ icMultiplier f i j := by sorry

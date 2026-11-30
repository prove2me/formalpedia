-- Prove2me | Theorems.hex_bc.hex_17.Thm_ReciprocityTheory_L2DbarEstimates_C_finrank_V
-- name    : ReciprocityTheory.L2DbarEstimates.C.finrank_V
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T09:19:59.631833+00:00
-- url     : https://prove2.me/theorems/bc17cc95-4a17-48ac-a8d8-4da17cd73dd4
-- title:
--   C: finrank V
-- statement:
--   The C construction uses the finrank V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/WeakHolomorphy/IntegralBumpProfOnePos.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/WeakHolomorphy/IntegralBumpProfOnePos.lean#L21-L23

import Definitions.hex_cc.hex_e6.Def_ReciprocityTheory_L2DbarEstimates_WeakHolomorphy_HoloWeakStatement
import Definitions.hex_fd.hex_62.Def_ReciprocityTheory_L2DbarEstimates_WeakHolomorphy_IntegralBumpProfOnePos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.C
open MeasureTheory Metric Set Filter Topology Complex
open scoped ENNReal
variable {n : ℕ}

theorem ReciprocityTheory.L2DbarEstimates.C.finrank_V (n : ℕ) : Module.finrank ℝ (V n) = 2 * n := by sorry

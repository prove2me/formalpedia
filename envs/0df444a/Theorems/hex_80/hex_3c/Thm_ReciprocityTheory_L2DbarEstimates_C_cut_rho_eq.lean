-- Prove2me | Theorems.hex_80.hex_3c.Thm_ReciprocityTheory_L2DbarEstimates_C_cut_rho_eq
-- name    : ReciprocityTheory.L2DbarEstimates.C.cut_rho_eq
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T10:15:44.039838+00:00
-- url     : https://prove2.me/theorems/803c542e-0e45-46ae-842c-f8a597e9f5c3
-- title:
--   C: cut rho eq
-- statement:
--   The C construction uses the cut rho eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/WeakHolomorphy/ExtCutA.lean#L55-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/WeakHolomorphy/ExtCutA.lean#L55-L59

import Definitions.hex_cc.hex_e6.Def_ReciprocityTheory_L2DbarEstimates_WeakHolomorphy_HoloWeakStatement
import Definitions.hex_b0.hex_bb.Def_ReciprocityTheory_L2DbarEstimates_WeakHolomorphy_ExtCutA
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
noncomputable section

theorem ReciprocityTheory.L2DbarEstimates.C.cut_rho_eq {ε s : ℝ} (h : 0 < s + ε) :
    s * halfLogRatioSqSecondDeriv ε s + halfLogRatioSqDeriv ε s = (s + ε * cutL ε s) / (s + ε) ^ 2 := by sorry

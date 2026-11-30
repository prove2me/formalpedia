-- Prove2me | Theorems.hex_a3.hex_fb.Thm_ReciprocityTheory_ChartRestriction_DS_det_left_mul_map_eq_det_pow
-- name    : ReciprocityTheory.ChartRestriction.DS.det_left_mul_map_eq_det_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:56:38.195137+00:00
-- url     : https://prove2.me/theorems/a3fb3547-0913-55d6-9a84-aa97321f2508
-- title:
--   DS: det left mul map eq det pow
-- statement:
--   The DS construction uses the det left mul map eq det pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/LeftMulMapEqTransposeConj.lean#L63-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/LeftMulMapEqTransposeConj.lean#L63-L65

import Definitions.hex_fa.hex_b3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_TriDens
import Definitions.hex_35.hex_11.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_LeftMulMapEqTransposeConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {N : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.det_left_mul_map_eq_det_pow (g : Matrix (Fin N) (Fin N) ℂ) :
    LinearMap.det (leftMulLinearMap g) = g.det ^ N := by sorry

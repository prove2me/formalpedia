-- Prove2me | Theorems.hex_90.hex_0b.Thm_ReciprocityTheory_AnForm_A_regMax_add_const
-- name    : ReciprocityTheory.AnForm.A.regMax_add_const
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T00:35:57.713762+00:00
-- url     : https://prove2.me/theorems/900b7337-9a43-4eb3-8b42-e7b7b9595276
-- title:
--   A: reg Max add const
-- statement:
--   The A construction uses the reg Max add const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/PlurisubharmonicFunctions/ContinuousTmaxShift.lean#L265-L285
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/PlurisubharmonicFunctions/ContinuousTmaxShift.lean#L265-L285

import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_2a.hex_f9.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_ContinuousTmaxShift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.A
open MeasureTheory Metric Filter Topology
open scoped ContDiff Interval
noncomputable section
variable {ι : Type*} [Fintype ι] [Nonempty ι]

theorem ReciprocityTheory.AnForm.A.regMax_add_const (η : ℝ) (t : ι → ℝ) (c : ℝ) :
    regMax η (fun j => t j + c) = regMax η t + c := by sorry

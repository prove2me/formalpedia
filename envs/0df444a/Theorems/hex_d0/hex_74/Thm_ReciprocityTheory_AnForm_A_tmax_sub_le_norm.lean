-- Prove2me | Theorems.hex_d0.hex_74.Thm_ReciprocityTheory_AnForm_A_tmax_sub_le_norm
-- name    : ReciprocityTheory.AnForm.A.tmax_sub_le_norm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T09:19:15.900696+00:00
-- url     : https://prove2.me/theorems/d07474c0-5963-43f6-b6b9-c51b0c78f8d2
-- title:
--   A: tmax sub le norm
-- statement:
--   The A construction uses the tmax sub le norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/PlurisubharmonicFunctions/ContinuousTmaxShift.lean#L43-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/PlurisubharmonicFunctions/ContinuousTmaxShift.lean#L43-L50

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

theorem ReciprocityTheory.AnForm.A.tmax_sub_le_norm (s t : ι → ℝ) : tmax s - tmax t ≤ ‖s - t‖ := by sorry

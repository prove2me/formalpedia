-- Prove2me | Theorems.hex_a4.hex_ae.Thm_ReciprocityTheory_AnForm_P_polydiscCutoff_eq_one_of_mem_ball
-- name    : ReciprocityTheory.AnForm.P.polydiscCutoff_eq_one_of_mem_ball
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:26:49.347282+00:00
-- url     : https://prove2.me/theorems/a4ae0ea0-e190-52b4-bd77-f4e492013604
-- title:
--   P: polydisc Cutoff eq one of mem ball
-- statement:
--   The P construction uses the polydisc Cutoff eq one of mem ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/RegGlue.lean#L122-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/RegGlue.lean#L122-L128

import Definitions.hex_45.hex_14.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegChart
import Definitions.hex_97.hex_04.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshRegMax
import Definitions.hex_d1.hex_6e.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_AtlasIndep
import Definitions.hex_1d.hex_92.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShift
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_d6.hex_3c.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegGlue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P
open MeasureTheory Metric ReciprocityTheory.AnForm.M FinHolAtlas
open scoped ContDiff
noncomputable section

theorem ReciprocityTheory.AnForm.P.polydiscCutoff_eq_one_of_mem_ball {e : ℕ} {z : Fin e → ℂ} (hz : z ∈ ball (0 : Fin e → ℂ) 1) : cutP z = 1 := by sorry

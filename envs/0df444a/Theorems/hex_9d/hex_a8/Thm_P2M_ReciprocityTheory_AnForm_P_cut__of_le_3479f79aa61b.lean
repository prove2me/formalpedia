-- Prove2me | Theorems.hex_9d.hex_a8.Thm_P2M_ReciprocityTheory_AnForm_P_cut__of_le_3479f79aa61b
-- name    : P2M_ReciprocityTheory_AnForm_P_cut__of_le_3479f79aa61b
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:26:46.718629+00:00
-- url     : https://prove2.me/theorems/9da8dfdc-24b1-5f56-ab53-1e45433d4dee
-- title:
--   P2 M Reciprocity Theory An Form P cut  of le 3479f79aa61b: P2 M Reciprocity Theory An Form P cut  of le 3479f79aa61b
-- statement:
--   The P2 M Reciprocity Theory An Form P cut  of le 3479f79aa61b construction uses the P2 M Reciprocity Theory An Form P cut  of le 3479f79aa61b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/RegGlue.lean#L101-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/RegGlue.lean#L101-L105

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

theorem P2M_ReciprocityTheory_AnForm_P_cut__of_le_3479f79aa61b {s : ℝ} (hs : s ≤ 1) : cutψ s = 0 := by sorry

alias «ReciprocityTheory».«AnForm».«P».«cutψ_of_le» := P2M_ReciprocityTheory_AnForm_P_cut__of_le_3479f79aa61b

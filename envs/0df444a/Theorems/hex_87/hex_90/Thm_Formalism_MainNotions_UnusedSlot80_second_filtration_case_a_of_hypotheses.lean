-- Prove2me | Theorems.hex_87.hex_90.Thm_Formalism_MainNotions_UnusedSlot80_second_filtration_case_a_of_hypotheses
-- name    : Formalism.MainNotions.UnusedSlot80.second_filtration_case_a_of_hypotheses
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:53:58.873153+00:00
-- url     : https://prove2.me/theorems/8790393e-6e87-59ee-a5ff-9bb9d3ace994
-- title:
--   Unused Slot80: second filtration case a of hypotheses
-- statement:
--   The Unused Slot80 construction uses the second filtration case a of hypotheses property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FrobeniusIterateUniformizerUnitProducts.lean#L181-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FrobeniusIterateUniformizerUnitProducts.lean#L181-L184

import Mathlib
import Definitions.hex_a9.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_FiltrationSaturationKiller
import Definitions.hex_c8.hex_3e.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusIterateUniformizerUnitProducts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc

theorem Formalism.MainNotions.UnusedSlot80.second_filtration_case_a_of_hypotheses (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (h : SecondFiltrationHypotheses D HW F) :
    SecondFiltrationArcLifting D HW F := by sorry

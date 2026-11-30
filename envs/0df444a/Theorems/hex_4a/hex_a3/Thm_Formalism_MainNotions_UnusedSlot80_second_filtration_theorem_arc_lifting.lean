-- Prove2me | Theorems.hex_4a.hex_a3.Thm_Formalism_MainNotions_UnusedSlot80_second_filtration_theorem_arc_lifting
-- name    : Formalism.MainNotions.UnusedSlot80.second_filtration_theorem_arc_lifting
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:51:24.30658+00:00
-- url     : https://prove2.me/theorems/4aa3a0bb-9108-5da2-8b87-0f3d671b21f9
-- title:
--   Unused Slot80: second filtration theorem arc lifting
-- statement:
--   The Unused Slot80 construction uses the second filtration theorem arc lifting property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FrobeniusIterateUniformizerUnitProducts.lean#L186-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FrobeniusIterateUniformizerUnitProducts.lean#L186-L187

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

theorem Formalism.MainNotions.UnusedSlot80.second_filtration_theorem_arc_lifting (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) : SecondFiltrationTheoremArcLifting D HW F := by sorry

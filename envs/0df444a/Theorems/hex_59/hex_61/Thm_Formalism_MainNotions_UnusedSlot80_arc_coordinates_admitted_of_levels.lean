-- Prove2me | Theorems.hex_59.hex_61.Thm_Formalism_MainNotions_UnusedSlot80_arc_coordinates_admitted_of_levels
-- name    : Formalism.MainNotions.UnusedSlot80.arc_coordinates_admitted_of_levels
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T12:46:01.673528+00:00
-- url     : https://prove2.me/theorems/596172e5-8856-4259-8a87-dc39977cd466
-- title:
--   Unused Slot80: arc coordinates admitted of levels
-- statement:
--   The Unused Slot80 construction uses the arc coordinates admitted of levels property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ArcCoordinatesAdmittedOfLevels.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ArcCoordinatesAdmittedOfLevels.lean#L13-L16

import Definitions.hex_59.hex_f1.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfLevelZeroParts
import Definitions.hex_f4.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesAdmittedOfLevels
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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup

theorem Formalism.MainNotions.UnusedSlot80.arc_coordinates_admitted_of_levels (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW)
    (Cm : CmpOf D.loc D.locA HW F) (hA : AdmArcA D HW F Cm) (h1 : LevelZeroModPLocal D HW) (h2 : LevelZeroModPRefinedLocal D HW) :
    ArcLiftingCoordinates D HW F Cm := by sorry

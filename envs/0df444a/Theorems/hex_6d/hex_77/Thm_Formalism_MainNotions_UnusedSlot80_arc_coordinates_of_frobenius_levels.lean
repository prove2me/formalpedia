-- Prove2me | Theorems.hex_6d.hex_77.Thm_Formalism_MainNotions_UnusedSlot80_arc_coordinates_of_frobenius_levels
-- name    : Formalism.MainNotions.UnusedSlot80.arc_coordinates_of_frobenius_levels
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:30:24.979699+00:00
-- url     : https://prove2.me/theorems/6d7737d8-9f75-58f1-9c74-17e38de60407
-- title:
--   Unused Slot80: arc coordinates of frobenius levels
-- statement:
--   The Unused Slot80 construction uses the arc coordinates of frobenius levels property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ArcCoordinatesOfFrobeniusLevels.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ArcCoordinatesOfFrobeniusLevels.lean#L16-L19

import Definitions.hex_43.hex_b6.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsPrimOfGood
import Definitions.hex_7c.hex_06.Def_Formalism_SharpRestriction_LevelLetterCocycles_SplitShapeLRec
import Definitions.hex_81.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_SplittingOfPolarShape
import Definitions.hex_95.hex_b4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfFrobeniusLevels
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

theorem Formalism.MainNotions.UnusedSlot80.arc_coordinates_of_frobenius_levels (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW)
    (Cm : CmpOf D.loc D.locA HW F) (hA : AdmArcA D HW F Cm) (h4 : Formalism.MainNotions.DeltaInvariantLattices.P4 D HW F Cm)
    (h9 : Formalism.MainNotions.DeltaInvariantLattices.P9 D HW F) (h2 : LevelZeroModPRefinedLocal D HW) : ArcLiftingCoordinates D HW F Cm := by sorry

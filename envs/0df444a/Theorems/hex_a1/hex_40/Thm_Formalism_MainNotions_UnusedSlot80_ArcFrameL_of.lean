-- Prove2me | Theorems.hex_a1.hex_40.Thm_Formalism_MainNotions_UnusedSlot80_ArcFrameL_of
-- name    : Formalism.MainNotions.UnusedSlot80.ArcFrameL_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:30:51.872128+00:00
-- url     : https://prove2.me/theorems/a1401317-c8e1-5e8a-b44f-78120e6ebc47
-- title:
--   Unused Slot80: Arc Frame L of
-- statement:
--   The Unused Slot80 construction uses the Arc Frame L of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ArcCoordinatesOfMembership.lean#L1073-L1101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ArcCoordinatesOfMembership.lean#L1073-L1101

import Definitions.hex_c4.hex_24.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfFrame
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Definitions.hex_17.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfMembership
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br

theorem Formalism.MainNotions.UnusedSlot80.ArcFrameL_of (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW)
    (Cm : CmpOf D.loc D.locA HW F) (h : AdmArcA D HW F Cm) (hSC : SecCritL D HW) : ArcFrameL D HW := by sorry

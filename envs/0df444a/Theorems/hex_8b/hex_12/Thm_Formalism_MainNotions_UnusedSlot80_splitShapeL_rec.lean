-- Prove2me | Theorems.hex_8b.hex_12.Thm_Formalism_MainNotions_UnusedSlot80_splitShapeL_rec
-- name    : Formalism.MainNotions.UnusedSlot80.splitShapeL_rec
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T13:09:27.008243+00:00
-- url     : https://prove2.me/theorems/8b12d53d-ced9-5e48-bc43-ea4f1413dca5
-- title:
--   Unused Slot80: split Shape L rec
-- statement:
--   The Unused Slot80 construction uses the split Shape L rec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SplitShapeLRec.lean#L11-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SplitShapeLRec.lean#L11-L15

import Definitions.hex_26.hex_5a.Def_Formalism_SharpRestriction_LevelLetterCocycles_SplitPolarLOf
import Definitions.hex_f4.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesAdmittedOfLevels
import Definitions.hex_49.hex_65.Def_Formalism_SharpRestriction_LevelLetterCocycles_PolarToPoleOfCtx
import Definitions.hex_7c.hex_06.Def_Formalism_SharpRestriction_LevelLetterCocycles_SplitShapeLRec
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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br

theorem Formalism.MainNotions.UnusedSlot80.splitShapeL_rec (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F)
    (hArc : AdmArcA D HW F Cm) (h1 : LevelZeroModPLocal D HW) (h2 : LevelZeroModPRefinedLocal D HW) (h23 : Formalism.MainNotions.LiftingTheory.adm23 D HW F)
    (h9 : Formalism.MainNotions.TruncatedSeriesCountingBounds.adm9 D) : Split.SplitShapeL D HW := by sorry

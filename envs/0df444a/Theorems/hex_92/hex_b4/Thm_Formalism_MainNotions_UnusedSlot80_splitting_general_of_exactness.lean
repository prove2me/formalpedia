-- Prove2me | Theorems.hex_92.hex_b4.Thm_Formalism_MainNotions_UnusedSlot80_splitting_general_of_exactness
-- name    : Formalism.MainNotions.UnusedSlot80.splitting_general_of_exactness
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:22:54.401567+00:00
-- url     : https://prove2.me/theorems/92b4aba7-0fe5-5090-9f82-5ccc349b9612
-- title:
--   Unused Slot80: splitting general of exactness
-- statement:
--   The Unused Slot80 construction uses the splitting general of exactness property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CancelUnitMulUniformizerPow.lean#L737-L741
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CancelUnitMulUniformizerPow.lean#L737-L741

import Definitions.hex_d5.hex_1c.Def_Formalism_SharpRestriction_LevelLetterCocycles_SplittingOfExactnessAndData
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_0d.hex_d1.Def_Formalism_SharpRestriction_LevelLetterCocycles_CancelUnitMulUniformizerPow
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
open Formalism.BasicNotions Formalism.BasicNotions.Loc

theorem Formalism.MainNotions.UnusedSlot80.splitting_general_of_exactness (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW)
    (Cm : CmpOf D.loc D.locA HW F) (hAdm : AdmSplitA D HW F Cm) (h6 : Formalism.MainNotions.DeltaInvariantLattices.P6 D HW F)
    (hH : Formalism.MainNotions.LiftingTheory.ConclusionH D HW F) (hTr : Formalism.MainNotions.LiftingTheory.ExistsUnitClasses D HW F) (hWX : Formalism.MainNotions.LiftingTheory.WachKillsQuotients D HW F)
    (hX : Split.DDExactL D HW) (hS : Split.SplitShapeL D HW) : SplittingArcLifting D HW F Cm := by sorry

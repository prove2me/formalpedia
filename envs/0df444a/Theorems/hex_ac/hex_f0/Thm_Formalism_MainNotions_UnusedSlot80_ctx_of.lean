-- Prove2me | Theorems.hex_ac.hex_f0.Thm_Formalism_MainNotions_UnusedSlot80_ctx_of
-- name    : Formalism.MainNotions.UnusedSlot80.ctx_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T12:27:53.404869+00:00
-- url     : https://prove2.me/theorems/acf0fd3c-8d8d-4d08-ace2-a519244c5267
-- title:
--   Unused Slot80: ctx of
-- statement:
--   The Unused Slot80 construction uses the ctx of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/MembershipCriterionOfLevelZero.lean#L18-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/MembershipCriterionOfLevelZero.lean#L18-L45

import Definitions.hex_7d.hex_9e.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecCritAll
import Definitions.hex_aa.hex_cc.Def_Formalism_SharpRestriction_LevelLetterCocycles_MembershipCriterionOfLevelZero
import Theorems.hex_30.hex_83.Thm_Formalism_MainNotions_UnusedSlot80_LevC_Ctx_hCA
import Theorems.hex_02.hex_34.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_ctx_of
import Theorems.hex_ad.hex_57.Thm_Formalism_MainNotions_UnusedSlot80_neZero_finrank_max_unramified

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

theorem Formalism.MainNotions.UnusedSlot80.ctx_of (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW)
    (Cm : CmpOf D.loc D.locA HW F) (h : AdmArcA D HW F Cm) (l : ℕ) [Fact l.Prime] (K LL : FinExt l)
    (hG : Good K 1 LL) (hCA : CaseA K LL) (h5l : 5 ≤ l) :
    haveI := neZero_finrank_max_unramified K
    LevC.Ctx ((HW l).W K 1 LL hG) := by sorry

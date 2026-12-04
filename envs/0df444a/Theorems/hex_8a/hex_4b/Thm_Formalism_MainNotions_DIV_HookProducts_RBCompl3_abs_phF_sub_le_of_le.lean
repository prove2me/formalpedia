-- Prove2me | Theorems.hex_8a.hex_4b.Thm_Formalism_MainNotions_DIV_HookProducts_RBCompl3_abs_phF_sub_le_of_le
-- name    : Formalism.MainNotions.DIV.HookProducts.RBCompl3.abs_phF_sub_le_of_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:15:41.686552+00:00
-- url     : https://prove2.me/theorems/8a4bc27f-7924-5d89-b74e-a776528102e5
-- title:
--   RBCompl3: abs ph F sub le of le
-- statement:
--   The RBCompl3 construction uses the abs ph F sub le of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/HookProducts/AbsPhFSubLeOfLe.lean#L24-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/HookProducts/AbsPhFSubLeOfLe.lean#L24-L36

import Definitions.hex_7a.hex_1c.Def_Formalism_LocalToGlobal_Divisibility_RecBridge
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_17.hex_4d.Def_Formalism_SharpRestriction_Divisibility_HookProducts_AbsPhFSubLeOfLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.HookProducts Formalism.MainNotions.DIV.HookProducts.RBCompl3
open Formalism.BasicNotions

theorem Formalism.MainNotions.DIV.HookProducts.RBCompl3.abs_phF_sub_le_of_le {y y' M : ℝ} (hy' : 1 ≤ y') (h : y' ≤ y) (hyM : y ≤ M) :
    |phF y - phF y'| ≤ (y - y') * Real.log M := by sorry

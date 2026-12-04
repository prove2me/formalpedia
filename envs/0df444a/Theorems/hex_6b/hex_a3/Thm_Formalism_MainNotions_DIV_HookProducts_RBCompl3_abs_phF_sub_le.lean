-- Prove2me | Theorems.hex_6b.hex_a3.Thm_Formalism_MainNotions_DIV_HookProducts_RBCompl3_abs_phF_sub_le
-- name    : Formalism.MainNotions.DIV.HookProducts.RBCompl3.abs_phF_sub_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:16:07.424997+00:00
-- url     : https://prove2.me/theorems/6ba3fd1c-67f5-5a77-b66b-e8fc0a2c53ad
-- title:
--   RBCompl3: abs ph F sub le
-- statement:
--   The RBCompl3 construction uses the abs ph F sub le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/HookProducts/AbsPhFSubLeOfLe.lean#L38-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/HookProducts/AbsPhFSubLeOfLe.lean#L38-L44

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

theorem Formalism.MainNotions.DIV.HookProducts.RBCompl3.abs_phF_sub_le {y y' M : ℝ} (hy : 1 ≤ y) (hy' : 1 ≤ y') (hyM : y ≤ M) (hy'M : y' ≤ M) :
    |phF y - phF y'| ≤ |y - y'| * Real.log M := by sorry

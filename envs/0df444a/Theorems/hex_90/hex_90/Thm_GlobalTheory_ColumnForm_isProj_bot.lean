-- Prove2me | Theorems.hex_90.hex_90.Thm_GlobalTheory_ColumnForm_isProj_bot
-- name    : GlobalTheory.ColumnForm.isProj_bot
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:18:00.214062+00:00
-- url     : https://prove2.me/theorems/9090f3ba-bc8a-5012-a15f-b2bec35b0d5a
-- title:
--   Column Form: is Proj bot
-- statement:
--   The Column Form construction uses the is Proj bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/IsProjBot.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/IsProjBot.lean#L14-L15

import Mathlib
import Definitions.hex_22.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsHermPairSelf
import Definitions.hex_58.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsProjBot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ColumnForm
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.ColumnForm.isProj_bot {X : Type} [AddCommGroup X] (u : Representation ℂ (Multiplicative X) V) :
    IsProj u ⊥ (fun _ => 1) 1 := by sorry

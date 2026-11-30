-- Prove2me | Theorems.hex_5f.hex_87.Thm_GlobalTheory_TorsionForm_Fibrewise_dBase_apply
-- name    : GlobalTheory.TorsionForm.Fibrewise.dBase_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:34:45.466+00:00
-- url     : https://prove2.me/theorems/5f871e54-f58d-4a00-8477-50d38cbd3f26
-- title:
--   Fibrewise: d Base apply
-- statement:
--   The Fibrewise construction uses the d Base apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DBaseApply.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DBaseApply.lean#L17-L19

import Mathlib
import Definitions.hex_b4.hex_10.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTorsionFormPoint_049da9a0b6d9fde7
import Definitions.hex_01.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DBaseApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory.TorsionForm
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Fibrewise
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}

theorem GlobalTheory.TorsionForm.Fibrewise.dBase_apply (β : Fin n → E) (ψ : E → ℂ) (b : E) (w : Ext (n + n + g)) :
    dBase β ψ b w = ∑ j, (d10 ψ b (β j) • wedge (dt g j) w + d01 ψ b (β j) • wedge (dtb g j) w) := by sorry

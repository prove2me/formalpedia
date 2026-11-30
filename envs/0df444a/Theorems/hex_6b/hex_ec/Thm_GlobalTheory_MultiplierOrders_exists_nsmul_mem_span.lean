-- Prove2me | Theorems.hex_6b.hex_ec.Thm_GlobalTheory_MultiplierOrders_exists_nsmul_mem_span
-- name    : GlobalTheory.MultiplierOrders.exists_nsmul_mem_span
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:17:58.792377+00:00
-- url     : https://prove2.me/theorems/6bec766b-3501-4dfe-b042-ea3bda55c66a
-- title:
--   Multiplier Orders: exists nsmul mem span
-- statement:
--   The Multiplier Orders construction uses the exists nsmul mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNsmulMemSpan.lean#L5-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNsmulMemSpan.lean#L5-L30

import Mathlib
import Definitions.hex_7a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNsmulMemSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.MultiplierOrders

theorem GlobalTheory.MultiplierOrders.exists_nsmul_mem_span {C : Type} [AddCommGroup C] [Module ℚ C] (S : Set C) (x : C)
    (hx : x ∈ Submodule.span ℚ S) : ∃ m : ℕ, 0 < m ∧ m • x ∈ Submodule.span ℤ S := by sorry

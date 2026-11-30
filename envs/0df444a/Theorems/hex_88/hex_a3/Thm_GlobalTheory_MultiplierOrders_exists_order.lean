-- Prove2me | Theorems.hex_88.hex_a3.Thm_GlobalTheory_MultiplierOrders_exists_order
-- name    : GlobalTheory.MultiplierOrders.exists_order
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:05:38.533192+00:00
-- url     : https://prove2.me/theorems/88a38779-0002-5ca3-91c3-3e3f48debf7b
-- title:
--   Multiplier Orders: exists order
-- statement:
--   The Multiplier Orders construction uses the exists order property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNsmulMemSpan.lean#L43-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNsmulMemSpan.lean#L43-L75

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

theorem GlobalTheory.MultiplierOrders.exists_order (C : Type) [Ring C] [Algebra ℚ C] [FiniteDimensional ℚ C] :
    ∃ OB : Subring C, Module.Finite ℤ OB ∧ ∀ b : C, ∃ m : ℕ, 0 < m ∧ (m : C) * b ∈ OB := by sorry

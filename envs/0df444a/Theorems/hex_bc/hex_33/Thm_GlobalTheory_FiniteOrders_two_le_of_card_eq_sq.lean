-- Prove2me | Theorems.hex_bc.hex_33.Thm_GlobalTheory_FiniteOrders_two_le_of_card_eq_sq
-- name    : GlobalTheory.FiniteOrders.two_le_of_card_eq_sq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:46:07.668965+00:00
-- url     : https://prove2.me/theorems/bc336f78-524d-4d82-b290-7ec81fd30158
-- title:
--   Finite Orders: two le of card eq sq
-- statement:
--   The Finite Orders construction uses the two le of card eq sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ExistsMulMulConjTransposeEqOne.lean#L117-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ExistsMulMulConjTransposeEqOne.lean#L117-L123

import Mathlib
import Definitions.hex_f0.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsMulMulConjTransposeEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module
open GlobalTheory GlobalTheory.FiniteOrders
variable {K : Type*} [Field K] [StarRing K]

theorem GlobalTheory.FiniteOrders.two_le_of_card_eq_sq {K : Type*} [Field K] [Finite K] {q : ℕ} (hq : Nat.card K = q ^ 2) :
    2 ≤ q := by sorry

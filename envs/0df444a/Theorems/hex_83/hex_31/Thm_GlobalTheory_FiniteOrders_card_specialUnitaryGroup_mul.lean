-- Prove2me | Theorems.hex_83.hex_31.Thm_GlobalTheory_FiniteOrders_card_specialUnitaryGroup_mul
-- name    : GlobalTheory.FiniteOrders.card_specialUnitaryGroup_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:34:32.561729+00:00
-- url     : https://prove2.me/theorems/83318803-5805-42e0-bf40-125d1c6f5fd8
-- title:
--   Finite Orders: card special Unitary Group mul
-- statement:
--   The Finite Orders construction uses the card special Unitary Group mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ExistsMulMulConjTransposeEqOne.lean#L503-L533
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ExistsMulMulConjTransposeEqOne.lean#L503-L533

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

theorem GlobalTheory.FiniteOrders.card_specialUnitaryGroup_mul [Finite K] {q : ℕ} (hq : Nat.card K = q ^ 2)
    (hs : ∃ a : K, star a ≠ a) (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    Nat.card (Matrix.specialUnitaryGroup ι K) * (q + 1) = Nat.card (Matrix.unitaryGroup ι K) := by sorry

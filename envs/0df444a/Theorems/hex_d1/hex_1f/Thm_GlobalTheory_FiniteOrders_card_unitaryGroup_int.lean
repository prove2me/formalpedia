-- Prove2me | Theorems.hex_d1.hex_1f.Thm_GlobalTheory_FiniteOrders_card_unitaryGroup_int
-- name    : GlobalTheory.FiniteOrders.card_unitaryGroup_int
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:34:39.780869+00:00
-- url     : https://prove2.me/theorems/d11f6e9d-2b44-48b3-9705-93a46600e1c3
-- title:
--   Finite Orders: card unitary Group int
-- statement:
--   The Finite Orders construction uses the card unitary Group int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ExistsMulMulConjTransposeEqOne.lean#L478-L501
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ExistsMulMulConjTransposeEqOne.lean#L478-L501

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

theorem GlobalTheory.FiniteOrders.card_unitaryGroup_int [Finite K] {q : ℕ} (hq : Nat.card K = q ^ 2)
    (hs : ∃ a : K, star a ≠ a) (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (Nat.card (Matrix.unitaryGroup ι K) : ℤ) =
      ∏ i ∈ Finset.range (Fintype.card ι), (q : ℤ) ^ i * (q ^ (i + 1) - (-1) ^ (i + 1)) := by sorry

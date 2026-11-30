-- Prove2me | Theorems.hex_77.hex_35.Thm_GlobalTheory_FiniteOrders_card_specialUnitaryGroup
-- name    : GlobalTheory.FiniteOrders.card_specialUnitaryGroup
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:23:01.044805+00:00
-- url     : https://prove2.me/theorems/77356ddc-2d82-4fd9-98ef-2a73c4f4b6f0
-- title:
--   Finite Orders: card special Unitary Group
-- statement:
--   The Finite Orders construction uses the card special Unitary Group property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ExistsMulMulConjTransposeEqOne.lean#L549-L562
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ExistsMulMulConjTransposeEqOne.lean#L549-L562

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

theorem GlobalTheory.FiniteOrders.card_specialUnitaryGroup [Finite K] {q : ℕ} (hq : Nat.card K = q ^ 2)
    (hs : ∃ a : K, star a ≠ a) (ι : Type*) [Fintype ι] [DecidableEq ι] {r : ℕ}
    (hr : Fintype.card ι = r) (h0 : 1 ≤ r) :
    (Nat.card (Matrix.specialUnitaryGroup ι K) : ℚ) =
      (q : ℚ) ^ (r ^ 2 - 1) * ∏ i ∈ Finset.Icc 2 r, (1 - (-1) ^ i * ((q : ℚ) ^ i)⁻¹) := by sorry

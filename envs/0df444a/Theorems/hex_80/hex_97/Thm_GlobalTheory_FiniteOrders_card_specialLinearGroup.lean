-- Prove2me | Theorems.hex_80.hex_97.Thm_GlobalTheory_FiniteOrders_card_specialLinearGroup
-- name    : GlobalTheory.FiniteOrders.card_specialLinearGroup
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:23:01.088779+00:00
-- url     : https://prove2.me/theorems/8097bac7-bcc5-432f-9aa3-f4a59f0a89eb
-- title:
--   Finite Orders: card special Linear Group
-- statement:
--   The Finite Orders construction uses the card special Linear Group property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ExistsMulMulConjTransposeEqOne.lean#L608-L629
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ExistsMulMulConjTransposeEqOne.lean#L608-L629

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
variable {F : Type*} [Field F] [Finite F]

theorem GlobalTheory.FiniteOrders.card_specialLinearGroup {q : ℕ} (hq : Nat.card F = q)
    (ι : Type*) [Fintype ι] [DecidableEq ι] {r : ℕ} (hr : Fintype.card ι = r) (h0 : 1 ≤ r) :
    (Nat.card (Matrix.SpecialLinearGroup ι F) : ℚ) =
      (q : ℚ) ^ (r ^ 2 - 1) * ∏ i ∈ Finset.Icc 2 r, (1 - ((q : ℚ) ^ i)⁻¹) := by sorry

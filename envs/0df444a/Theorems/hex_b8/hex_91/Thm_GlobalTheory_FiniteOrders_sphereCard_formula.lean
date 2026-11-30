-- Prove2me | Theorems.hex_b8.hex_91.Thm_GlobalTheory_FiniteOrders_sphereCard_formula
-- name    : GlobalTheory.FiniteOrders.sphereCard_formula
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:34:38.73389+00:00
-- url     : https://prove2.me/theorems/b891c35f-141e-4e1c-a96c-3897bfeadaff
-- title:
--   Finite Orders: sphere Card formula
-- statement:
--   The Finite Orders construction uses the sphere Card formula property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ExistsMulMulConjTransposeEqOne.lean#L197-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ExistsMulMulConjTransposeEqOne.lean#L197-L240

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

theorem GlobalTheory.FiniteOrders.sphereCard_formula [Finite K] {q : ℕ} (hq : Nat.card K = q ^ 2)
    (hs : ∃ a : K, star a ≠ a) (n : ℕ) :
    (q : ℤ) * sphereCard K n 1 = q ^ n * (q ^ n - (-1) ^ n) ∧
    (q : ℤ) * sphereCard K n 0 = q ^ (2 * n) + (-1) ^ n * (q - 1) * q ^ n := by sorry

-- Prove2me | Theorems.hex_8a.hex_1e.Thm_GlobalTheory_FiniteOrders_sphereCard_succ_one
-- name    : GlobalTheory.FiniteOrders.sphereCard_succ_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:34:57.014042+00:00
-- url     : https://prove2.me/theorems/8a1e90f4-f3f2-43e7-9f91-a74f593006da
-- title:
--   Finite Orders: sphere Card succ one
-- statement:
--   The Finite Orders construction uses the sphere Card succ one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ExistsMulMulConjTransposeEqOne.lean#L242-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ExistsMulMulConjTransposeEqOne.lean#L242-L249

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

theorem GlobalTheory.FiniteOrders.sphereCard_succ_one [Finite K] {q : ℕ} (hq : Nat.card K = q ^ 2)
    (hs : ∃ a : K, star a ≠ a) (n : ℕ) :
    (sphereCard K (n + 1) 1 : ℤ) = q ^ n * (q ^ (n + 1) - (-1) ^ (n + 1)) := by sorry

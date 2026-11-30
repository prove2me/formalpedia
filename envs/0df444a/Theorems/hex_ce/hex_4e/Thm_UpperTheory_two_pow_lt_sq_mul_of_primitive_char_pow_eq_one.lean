-- Prove2me | Theorems.hex_ce.hex_4e.Thm_UpperTheory_two_pow_lt_sq_mul_of_primitive_char_pow_eq_one
-- name    : UpperTheory.two_pow_lt_sq_mul_of_primitive_char_pow_eq_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:32:42.877637+00:00
-- url     : https://prove2.me/theorems/ce4e92f0-3fdb-5da9-afd3-31bf4dceeb1b
-- title:
--   Upper Theory: two pow lt sq mul of primitive char pow eq one
-- statement:
--   The Upper Theory construction uses the two pow lt sq mul of primitive char pow eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SymplecticGSp4/TwoPowLtSqMulOfPrimitiveCharPowEqOne.lean#L61-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SymplecticGSp4/TwoPowLtSqMulOfPrimitiveCharPowEqOne.lean#L61-L120

import Mathlib
import Definitions.hex_59.hex_2b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_TwoPowLtSqMulOfPrimitiveCharPowEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.two_pow_lt_sq_mul_of_primitive_char_pow_eq_one :
    ∀ (O : Type) [CommRing O] [IsDomain O] (n : ℕ) (ξ : DirichletCharacter O (2 ^ n)), ξ.IsPrimitive → ∀ v a u : ℕ, Odd v → 1 < v → Odd u → ξ (v : ZMod (2 ^ n)) ^ (2 ^ a * u) = 1 → 2 ^ n < v ^ 2 * 2 ^ a := by sorry

-- Prove2me | Theorems.hex_9b.hex_02.Thm_Erdos274_divisors_inter_divisorClosure
-- name    : Erdos274.divisors_inter_divisorClosure
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:00:39.571183+00:00
-- url     : https://prove2.me/theorems/9b020a81-abdf-44a5-ac6f-b5d30c07a095
-- title:
--   Erdos274: divisors inter divisor Closure
-- statement:
--   Intersecting one divisor set with a divisor closure yields the closure
--   of the gcds.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/DivisorMass.lean#L145-L160
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/DivisorMass.lean#L145-L160

module
public import Mathlib.Data.Nat.Totient
public import Mathlib.Algebra.Order.Star.Basic
public import Definitions.hex_58.hex_53.Def_Erdos274_Arithmetic_DivisorMass
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Finset

theorem Erdos274.divisors_inter_divisorClosure {m : ℕ} (hm : m ≠ 0) {R : Finset ℕ}
    (hR : ∀ r ∈ R, r ≠ 0) :
    m.divisors ∩ divisorClosure R = divisorClosure (R.image (Nat.gcd m)) := by sorry

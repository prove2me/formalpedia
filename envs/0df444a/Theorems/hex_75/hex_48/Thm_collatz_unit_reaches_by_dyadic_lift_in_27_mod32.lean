-- Prove2me | Theorems.hex_75.hex_48.Thm_collatz_unit_reaches_by_dyadic_lift_in_27_mod32
-- name    : collatz_unit_reaches_by_dyadic_lift_in_27_mod32
-- status  : Proved
-- author  : @studer
-- created : 2026-12-08T20:03:48.157223+00:00
-- url     : https://prove2.me/theorems/7548b1a4-68e1-5042-b77f-dcfcc0682e90
-- title:
--   Bounded-size dyadic lift of every unit into the 27 mod 32 Collatz class
-- statement:
--   For every positive integer $y$ coprime to $3$, there is $x\equiv27\pmod{32}$ with $x\le 2^{52}y$ and a checked dyadic exponent at most $53$ such that nine ordinary Collatz steps from $x$ reach $2^e y$.
-- source:
--   Explicit bounded-size lift from the fixed five-shortcut 27 mod 32 itinerary.

import Definitions.hex_98.hex_5d.Def_collatzStepMap
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Ring

theorem collatz_unit_reaches_by_dyadic_lift_in_27_mod32 (y : ℕ) (hunit : ¬ 3 ∣ y) :
    ∃ x e : ℕ, 0 < x ∧ x % 32 = 27 ∧ x ≤ 2^52*y ∧ e ≤ 53 ∧
      collatzStep^[9] x = 2^e*y := by sorry

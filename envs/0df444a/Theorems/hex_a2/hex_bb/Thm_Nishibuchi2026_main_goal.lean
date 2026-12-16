-- Prove2me | Theorems.hex_a2.hex_bb.Thm_Nishibuchi2026_main_goal
-- name    : Nishibuchi2026.main_goal
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T22:25:55.550464+00:00
-- url     : https://prove2.me/theorems/a2bbc22b-c922-5dcf-ad8c-cbff2aea40b8
-- title:
--   Theorem 1: there are infinitely many non-Wall-Sun-Sun primes
-- statement:
--   The set of primes p such that p^2 does not divide F_{p-(p/5)} is infinite.
-- source:
--   Y. Nishibuchi, Infinitude of non-Wall-Sun-Sun primes, arXiv:2612.24870 (2026), Theorem 1

import Definitions.hex_54.hex_5f.Def_Nishibuchi2026_Defs
import Mathlib

namespace Nishibuchi2026

open Finset

theorem main_goal : {p : ℕ | p.Prime ∧ ¬ p ^ 2 ∣ Nat.fib (fibIndex p)}.Infinite := by
  sorry

end Nishibuchi2026

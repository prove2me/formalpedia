-- Prove2me | Theorems.hex_c9.hex_73.Thm_JezernikReineke2026_fib_E_step
-- name    : JezernikReineke2026.fib_E_step
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:02:20.125323+00:00
-- url     : https://prove2.me/theorems/c973c38a-db90-55ad-8b05-61ef0f7bab65
-- title:
--   Proposition 3.12 proof: the exponent drop at dimension vector (d + 1, d + r)
-- statement:
--   For j >= 1: E(d + 1, d + r) - E(d, d + r) = -1 - 3(d - r) and this is at most -1 - 1.5 d.
-- source:
--   U. Jezernik and M. Reineke, Optimality of finite field dimension expanders, arXiv:2610.32394 (2026), Section 3.4, proof of Proposition 3.9

import Definitions.hex_9c.hex_c8.Def_JezernikReineke2026_Defs
import Mathlib

namespace JezernikReineke2026

open Module Filter Topology

theorem fib_E_step (j : ℕ) (hj : 1 ≤ j) :
    Eform 2 (2 * (Nat.fib (2 * j) : ℝ)) (Nat.fib (2 * j) + 1) (Nat.fib (2 * j) + Nat.fib (2 * j - 2)) -
        Eform 2 (2 * (Nat.fib (2 * j) : ℝ)) (Nat.fib (2 * j)) (Nat.fib (2 * j) + Nat.fib (2 * j - 2))
      = -1 - 3 * ((Nat.fib (2 * j) : ℝ) - Nat.fib (2 * j - 2)) ∧
    -1 - 3 * ((Nat.fib (2 * j) : ℝ) - Nat.fib (2 * j - 2)) ≤ -1 - 1.5 * (Nat.fib (2 * j) : ℝ) := by
  sorry

end JezernikReineke2026

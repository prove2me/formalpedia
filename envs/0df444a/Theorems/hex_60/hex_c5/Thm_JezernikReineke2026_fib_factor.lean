-- Prove2me | Theorems.hex_60.hex_c5.Thm_JezernikReineke2026_fib_factor
-- name    : JezernikReineke2026.fib_factor
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T14:59:52.836083+00:00
-- url     : https://prove2.me/theorems/60c5f5c3-69ba-558b-b8ca-4bf663dbe641
-- title:
--   Section 3.4: r = floor(eps d) is the critical term
-- statement:
--   For j >= 1: (eps d - r)(epsHat d - r) = 1, epsHat d - r > 1, 0 < eps d - r < 1, and r = floor(eps d).
-- source:
--   U. Jezernik and M. Reineke, Optimality of finite field dimension expanders, arXiv:2610.32394 (2026), Section 3.4, footnote

import Definitions.hex_9c.hex_c8.Def_JezernikReineke2026_Defs
import Mathlib

namespace JezernikReineke2026

open Module Filter Topology

theorem fib_factor (j : ℕ) (hj : 1 ≤ j) :
    (epsOpt 2 * Nat.fib (2 * j) - Nat.fib (2 * j - 2)) *
        ((epsOpt 2)⁻¹ * Nat.fib (2 * j) - Nat.fib (2 * j - 2)) = 1 ∧
      1 < (epsOpt 2)⁻¹ * Nat.fib (2 * j) - Nat.fib (2 * j - 2) ∧
      0 < epsOpt 2 * Nat.fib (2 * j) - Nat.fib (2 * j - 2) ∧
      epsOpt 2 * Nat.fib (2 * j) - Nat.fib (2 * j - 2) < 1 ∧
      ⌊epsOpt 2 * Nat.fib (2 * j)⌋₊ = Nat.fib (2 * j - 2) := by
  sorry

end JezernikReineke2026

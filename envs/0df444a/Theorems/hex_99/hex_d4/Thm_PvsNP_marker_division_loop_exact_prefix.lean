-- Prove2me | Theorems.hex_99.hex_d4.Thm_PvsNP_marker_division_loop_exact_prefix
-- name    : PvsNP.marker_division_loop_exact_prefix
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T23:50:16.617502+00:00
-- url     : https://prove2.me/theorems/99d4ec3b-717a-59cf-962e-09564c428e1c
-- title:
--   A marker division loop gives the exact quotient and remainder at every cutoff
-- statement:
--   A source counter starts at c, and the quotient counter and finite-control residue start at zero. Each tick decrements a positive source and increments the residue. When that increment wraps at a positive base B, the same tick increments the quotient counter and resets the residue. After any t≤c ticks the three values are c−t, floor(t/B), and t modulo B.
-- source:
--   Fischer, Meyer and Rosenberg, Counter Machines and Counter Languages, Theorem 3.1 tape-stack simulation. https://people.csail.mit.edu/meyer/counter-machines-and-counter-languages-theoryofcomputingsystems.pdf#page=9 . Exact prefix for the chosen one-tick carry implementation in PvsNPMarkerStackCounterBudgets.lean.

import Mathlib

set_option autoImplicit false

theorem PvsNP.marker_division_loop_exact_prefix (base ticks source : ℕ) (positive : 0 < base) (fits : ticks ≤ source) :
    let step := fun (c : ℕ × ℕ × ℕ) =>
      if c.1 = 0 then c
      else if c.2.2 + 1 = base then (c.1 - 1, c.2.1 + 1, 0)
      else (c.1 - 1, c.2.1, c.2.2 + 1)
    Nat.iterate step ticks (source, 0, 0) =
      (source - ticks, ticks / base, ticks % base) := by sorry

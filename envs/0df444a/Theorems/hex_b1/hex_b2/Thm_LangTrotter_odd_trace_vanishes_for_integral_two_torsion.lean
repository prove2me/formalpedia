-- Prove2me | Theorems.hex_b1.hex_b2.Thm_LangTrotter_odd_trace_vanishes_for_integral_two_torsion
-- name    : LangTrotter.odd_trace_vanishes_for_integral_two_torsion
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-15T05:00:02.786625+00:00
-- url     : https://prove2.me/theorems/b1b2ccff-454a-5a5d-9050-cb06f04d8906
-- title:
--   Vanishing of the fixed odd-trace count and constant for a model with rational two-torsion
-- statement:
--   For an integral short Weierstrass equation with an integral cubic root and any odd target trace, the exact-trace count is identically zero, the residue density is zero at every even modulus, and the Lang–Trotter constant is zero.
-- source:
--   Lang–Trotter mission on Prove2Me, https://prove2.me/missions/c1d20c51-cb77-41e7-834d-e993536338be . The relation between the finite-level Frobenius trace class and the Euler factors of the non-CM constant is discussed in Baier and Jones, A refined version of the Lang–Trotter conjecture, §4 and Eq. (17), https://arxiv.org/html/0801.3946 . Uses the proved rational two-torsion milestone https://prove2.me/theorems/74547d10-c1b7-5bbb-b101-7d2ebb3a206a .

import Theorems.hex_74.hex_54.Thm_LangTrotter_trace_even_of_integral_root

open LangTrotter

theorem LangTrotter.odd_trace_vanishes_for_integral_two_torsion (A B r a : ℤ) (hr : r^3 + A*r + B = 0) (ha : Odd a) :
    (∀ N, count A B a N = 0) ∧
    (∀ m : ℕ, Even m → residueDensity A B a m = 0) ∧
    langTrotterConstant A B a = 0 := by sorry

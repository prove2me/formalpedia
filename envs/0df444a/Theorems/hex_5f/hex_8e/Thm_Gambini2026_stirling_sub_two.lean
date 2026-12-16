-- Prove2me | Theorems.hex_5f.hex_8e.Thm_Gambini2026_stirling_sub_two
-- name    : Gambini2026.stirling_sub_two
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T02:27:10.337953+00:00
-- url     : https://prove2.me/theorems/5f8e6a8c-ffa8-522e-85bb-d399db904f59
-- title:
--   24 s(N, N - 2) = N (N - 1)(N - 2)(3N - 1)
-- statement:
--   For N >= 2, 24 s(N, N - 2) = N (N - 1)(N - 2)(3N - 1), the case k = 2 of Lemma 2.1.
-- source:
--   A. Gambini, Counterexamples to valuation formulas for Stirling numbers of the first kind, arXiv:2612.21939 (2026), Section 3

import Definitions.hex_de.hex_ec.Def_Gambini2026_Defs
import Mathlib

namespace Gambini2026

theorem stirling_sub_two (N : ℕ) (hN : 2 ≤ N) :
    24 * Nat.stirlingFirst N (N - 2) = N * (N - 1) * (N - 2) * (3 * N - 1) := by
  sorry

end Gambini2026

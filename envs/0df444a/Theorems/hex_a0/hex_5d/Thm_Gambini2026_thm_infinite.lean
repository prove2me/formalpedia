-- Prove2me | Theorems.hex_a0.hex_5d.Thm_Gambini2026_thm_infinite
-- name    : Gambini2026.thm_infinite
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T02:25:00.602971+00:00
-- url     : https://prove2.me/theorems/a05d96ff-70f3-5d00-ad3e-2285cab77826
-- title:
--   Theorem 4.3: v_37(s(a 37^n, a 37^n - 284)) = n + 2 for n >= 3
-- statement:
--   For every a >= 1 not divisible by 37 and every n >= 3, v_37(s(a 37^n, a 37^n - 284)) = n + 2 (the main claim; the Hong and Qiu formula predicts n + 1). The n = 2 values and the minimality of the threshold 3 are not stated.
-- source:
--   A. Gambini, Counterexamples to valuation formulas for Stirling numbers of the first kind, arXiv:2612.21939 (2026), Theorem 4.3

import Definitions.hex_de.hex_ec.Def_Gambini2026_Defs
import Mathlib

namespace Gambini2026

theorem thm_infinite (a n : ℕ) (ha : 1 ≤ a) (hpa : ¬ 37 ∣ a) (hn : 3 ≤ n) :
    padicValNat 37 (Nat.stirlingFirst (a * 37 ^ n) (a * 37 ^ n - 284)) = n + 2 := by
  sorry

end Gambini2026

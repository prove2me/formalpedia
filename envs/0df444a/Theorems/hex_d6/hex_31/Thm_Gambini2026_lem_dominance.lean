-- Prove2me | Theorems.hex_d6.hex_31.Thm_Gambini2026_lem_dominance
-- name    : Gambini2026.lem_dominance
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T02:26:10.579771+00:00
-- url     : https://prove2.me/theorems/d631fbc6-c015-5d25-bbdc-ffa3277a6efd
-- title:
--   Lemma 3.1: the dominant term
-- statement:
--   If f = c X^r + sum_(j > r) c_j X^j with c nonzero, v_p(c_j) >= -D, p not dividing the integer a and n > D + v_p(c), then v_p(f(a p^n)) = r n + v_p(c).
-- source:
--   A. Gambini, Counterexamples to valuation formulas for Stirling numbers of the first kind, arXiv:2612.21939 (2026), Lemma 3.1

import Definitions.hex_de.hex_ec.Def_Gambini2026_Defs
import Mathlib

namespace Gambini2026

theorem lem_dominance (p : ℕ) [Fact p.Prime] (f : Polynomial ℚ) (r : ℕ) (D : ℤ) (a : ℤ) (n : ℕ)
    (hlow : ∀ j < r, f.coeff j = 0) (hc : f.coeff r ≠ 0)
    (hD : ∀ j, r < j → f.coeff j ≠ 0 → -D ≤ padicValRat p (f.coeff j))
    (ha : ¬ (p : ℤ) ∣ a) (hn : D + padicValRat p (f.coeff r) < n) :
    padicValRat p (f.eval ((a : ℚ) * (p : ℚ) ^ n)) = r * n + padicValRat p (f.coeff r) := by
  sorry

end Gambini2026

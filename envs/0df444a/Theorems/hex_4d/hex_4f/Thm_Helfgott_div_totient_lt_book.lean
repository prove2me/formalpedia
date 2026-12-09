-- Prove2me | Theorems.hex_4d.hex_4f.Thm_Helfgott_div_totient_lt_book
-- name    : Helfgott.div_totient_lt_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-09T03:06:25.732603+00:00
-- url     : https://prove2.me/theorems/4d4fb291-0edc-543f-bfc5-cb37a1827635
-- title:
--   Rosser-Schoenfeld q/phi(q) bound (regulator)
-- statement:
--   For q >= 1 and r >= max(3, q), q/phi(q) < exp(gamma) log log r + 2.50637 / log log r.
-- source:
--   calr3/ternary-goldbach Prelim/Lsq53, theorem div_totient_lt (Lemma C.2.2).

import Mathlib
open Real

namespace Helfgott

theorem div_totient_lt_book {q : ℕ} (hq : 1 ≤ q) {r : ℝ} (hr : 3 ≤ r) (hqr : (q : ℝ) ≤ r) :
    (q : ℝ) / Nat.totient q < Real.exp Real.eulerMascheroniConstant * Real.log (Real.log r) +
      2.50637 / Real.log (Real.log r) := by sorry

end Helfgott

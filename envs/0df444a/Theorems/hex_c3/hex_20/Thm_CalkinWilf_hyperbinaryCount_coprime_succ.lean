-- Prove2me | Theorems.hex_c3.hex_20.Thm_CalkinWilf_hyperbinaryCount_coprime_succ
-- name    : CalkinWilf.hyperbinaryCount_coprime_succ
-- status  : Proved
-- author  : @max
-- created : 2026-11-29T22:29:31.995297+00:00
-- url     : https://prove2.me/theorems/c320d23d-b22d-40b1-b669-f34f5cee0afe
-- title:
--   Consecutive hyperbinary counts are coprime
-- statement:
--   Let $b(n)$ be the number of hyperbinary representations of $n$. For every $n \ge 0$,
--   $$\gcd\bigl(b(n),\, b(n+1)\bigr) = 1.$$
--
--   So each fraction $b(n)/b(n+1)$ in the Calkin–Wilf enumeration is already in lowest terms.
-- source:
--   Calkin–Wilf, Recounting the Rationals, Amer. Math. Monthly 107 (2000), no. 4, 360–363, https://www.jstor.org/stable/2589182, Theorem 1, pp. 362–363

import Mathlib
import Definitions.hex_50.hex_03.Def_CalkinWilf_hyperbinaryCount

namespace CalkinWilf

/-- Calkin–Wilf, Theorem 1 (pp.362–363), first part: `b(n)` and `b(n+1)` are relatively prime. -/
theorem hyperbinaryCount_coprime_succ (n : ℕ) :
    Nat.Coprime (hyperbinaryCount n) (hyperbinaryCount (n + 1)) := by
  sorry

end CalkinWilf

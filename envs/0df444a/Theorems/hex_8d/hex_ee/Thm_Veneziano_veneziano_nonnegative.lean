-- Prove2me | Theorems.hex_8d.hex_ee.Thm_Veneziano_veneziano_nonnegative
-- name    : Veneziano.veneziano_nonnegative
-- status  : Open
-- author  : @fabianocaruana
-- created : 2026-12-19T08:50:02.714514+00:00
-- url     : https://prove2.me/theorems/8dee9b41-d81c-5578-aac8-baf98cea087d
-- title:
--   Nonnegativity of Veneziano coefficients at all levels
-- statement:
--   Let $D$ be an integer spacetime dimension with $4 \le D \le 26$. For each integer $n \ge -1$ and integer spin $0 \le \ell \le n+1$, let $a_{n,\ell}^{(D)}$ denote the rational Veneziano partial-wave coefficient given by the linked double-sum definition, with level $n+1$ and parameter $q=D-3$. Prove that
--
--   $$a_{n,\ell}^{(D)} \ge 0.$$
--
--   The claim concerns every level, not just a finite range. It allows vanishing coefficients.
--
--   **Formalization Note**: The coefficient is `Veneziano.coefficientDoubleSum`. The statement is the unbounded `VenezianoNonnegativeConjecture` from `VenezianoPositivity.lean`, with its quantifiers written out explicitly.

import Mathlib
import Definitions.hex_c7.hex_7a.Def_VenezianoDoubleSum

namespace Veneziano
theorem veneziano_nonnegative :
  ∀ (d : ℕ) (n : ℤ) (l : ℕ),
    4 ≤ d → d ≤ 26 → -1 ≤ n → l ≤ Int.toNat (n + 1) →
      0 ≤ coefficientDoubleSum d n l := by sorry
end Veneziano

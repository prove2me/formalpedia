-- Prove2me | Theorems.hex_a0.hex_8a.Thm_LefebvreLemmas_alg_int_poly_four_fives_never_eight
-- name    : LefebvreLemmas.alg_int_poly_four_fives_never_eight
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:33:27.168562+00:00
-- url     : https://prove2.me/theorems/a08a2d32-8c3c-550e-9172-e5fb2cdf88d9
-- title:
--   Int poly four fives never eight
-- statement:
--   Let $p \in \mathbb{Z}[x]$ and let $a, b, c, d$ be four distinct integers with
--   $p(a) = p(b) = p(c) = p(d) = 5$. Then $p(k) \neq 8$ for every integer $k$.
--   (Write $p - 5 = (x-a)(x-b)(x-c)(x-d)\,q$; then $3$ would be a multiple of a product of four distinct integers.)
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Folklore (classical olympiad problem on integer polynomials).

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas
theorem alg_int_poly_four_fives_never_eight (p : Polynomial ℤ) (a b c d : ℤ) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (ha : p.eval a = 5) (hb : p.eval b = 5)
    (hc : p.eval c = 5) (hd : p.eval d = 5) (k : ℤ) : p.eval k ≠ 8 := by sorry
end LefebvreLemmas

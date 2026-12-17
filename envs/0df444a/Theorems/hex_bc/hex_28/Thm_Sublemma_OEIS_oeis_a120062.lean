-- Prove2me | Theorems.hex_bc.hex_28.Thm_Sublemma_OEIS_oeis_a120062
-- name    : Sublemma.OEIS.oeis_a120062
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T03:16:34.658534+00:00
-- url     : https://prove2.me/theorems/bc28d1f8-6226-54d2-b101-0df69af9ec43
-- title:
--   A120062: Number of triangles with integer sides a <= b <= c having integer inradius n.
-- statement:
--   # A120062: Number of triangles with integer sides a <= b <= c having integer inradius n.
--
--   Source: https://oeis.org/A120062
--   Credit: @Squee451
--
--   Conjecture (in the entry's comments): It is conjectured that the longest possible side c of a
--   triangle with integer sides and inradius n is given by A057721(n) = n^4 + 3*n^2 + 1.
--   (A057721: 5, 29, 109, 305, ... for n = 1, 2, 3, 4. For n = 1 the only triangle is (3, 4, 5).)
--
--   Conventions.
--   * A triangle with sides `a ≤ b ≤ c` is nondegenerate: `0 < a` and `c < a + b`.
--   * Its inradius is `r` exactly when `area = r * s` with `s = (a+b+c)/2`; by Heron's formula
--     `area^2 = s (s-a) (s-b) (s-c)` this is `r^2 * s = (s-a) (s-b) (s-c)`, and multiplying by 8 gives
--     the integer equation used here:
--     `(b + c - a) * (a + c - b) * (a + b - c) = 4 * r^2 * (a + b + c)`.
--     (For (3, 4, 5): `6 * 4 * 2 = 48 = 4 * 1 * 12`.)
--   * The statement has both halves of "the longest possible side is n^4 + 3n^2 + 1": a triangle with
--     inradius `n` and longest side `n^4 + 3n^2 + 1` exists, and no triangle with inradius `n` has a
--     longer side. The first half is the remark of David W. Wilson in the entry (the triangle
--     `(n^2 + 2, n^4 + 2n^2 + 1, n^4 + 3n^2 + 1)`); the second half is the conjecture proper.
-- source:
--   https://oeis.org/A120062

import Mathlib
import Definitions.hex_c4.hex_40.Def_Sublemma_Rem_oeis_a120062

set_option autoImplicit false

open Problem

namespace Sublemma.OEIS
theorem oeis_a120062 : ∀ n : ℕ, 1 ≤ n →
    (∃ a b : ℕ, HasInradius n a b (n ^ 4 + 3 * n ^ 2 + 1)) ∧
    ∀ a b c : ℕ, HasInradius n a b c → c ≤ n ^ 4 + 3 * n ^ 2 + 1 := by sorry
end Sublemma.OEIS

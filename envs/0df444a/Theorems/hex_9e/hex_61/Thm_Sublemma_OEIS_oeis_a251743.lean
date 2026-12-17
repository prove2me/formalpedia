-- Prove2me | Theorems.hex_9e.hex_61.Thm_Sublemma_OEIS_oeis_a251743
-- name    : Sublemma.OEIS.oeis_a251743
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T12:33:56.972424+00:00
-- url     : https://prove2.me/theorems/9e612a77-b10b-5961-a1fe-673f9f22a598
-- title:
--   OEIS A251743: closed form, recurrence and generating function of the node-pair counts
-- statement:
--   # OEIS A251743: closed form, recurrence and generating function of the node-pair counts
--
--   Source: https://oeis.org/A251743 (OEIS Foundation, CC BY-SA 4.0).
--   Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
--
--   Entry A251743 (Dhruv Matani, Dec 07 2014), offset 1: Pairs of nodes in a complete binary tree that
--   are at an absolute height difference of less than 2 from each other. Data: 3, 13, 49, 185, 713, ...
--   The entry's program computes a(n) = Sum_{level=1..n} (2^level + binomial(2^level, 2)).
--   Conjectures from Colin Barker, Dec 09 2014: a(n) = (3*2^n+2^(1+2*n)-5)/3.
--   a(n) = 6*a(n-1)-7*a(n-2)-6*a(n-3)+8*a(n-4). G.f.: x*(8*x-3) / ((x-1)*(2*x-1)*(4*x-1)).
--
--   Formalization notes:
--   * a(n) is taken from the entry's program: the sum over levels 1..n of 2^level + binomial(2^level, 2).
--   * The recurrence is stated for n > 4, so that all four earlier terms a(n-4), ..., a(n-1) are
--     listed terms (offset 1). The recurrence is stated over the integers.
--   * The generating function is the power series with coefficient a(n) at x^n for n >= 1 and
--     coefficient 0 at x^0; the identity is stated with the denominator multiplied out, as
--     G * ((X-1)*(2*X-1)*(4*X-1)) = X*(8*X-3) in the power series ring over the rationals.
--   * Controls from the entry: the definition gives a(1) = 3, a(2) = 13, a(3) = 49, a(4) = 185.
-- source:
--   https://oeis.org/A251743 (OEIS Foundation, CC BY-SA 4.0).

import Mathlib
import Definitions.hex_cd.hex_54.Def_Sublemma_Rem_oeis_a251743

set_option autoImplicit false

open Problem

namespace Sublemma.OEIS
theorem oeis_a251743 :
    (∀ n : ℕ, 1 ≤ n → (a n : ℚ) = (3 * 2 ^ n + 2 ^ (1 + 2 * n) - 5) / 3) ∧
    (∀ n : ℕ, 4 < n →
      (a n : ℤ) = 6 * a (n - 1) - 7 * a (n - 2) - 6 * a (n - 3) + 8 * a (n - 4)) ∧
    G * ((PowerSeries.X - 1) * (2 * PowerSeries.X - 1) * (4 * PowerSeries.X - 1)) =
      PowerSeries.X * (8 * PowerSeries.X - 3) := by sorry
end Sublemma.OEIS

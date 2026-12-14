-- Prove2me | Theorems.hex_a7.hex_b5.Thm_OppermannConjecture_upper
-- name    : OppermannConjecture.upper
-- status  : Open
-- author  : @Brian Carpenter
-- created : 2026-12-14T03:33:14.436617+00:00
-- url     : https://prove2.me/theorems/a7b50862-9006-5071-8f19-75540643b698
-- title:
--   Oppermann's conjecture - upper interval
-- statement:
--   For every natural number $n>1$ there is a prime $q$ satisfying
--   $$
--   n^2 < q < n^2+n.
--   $$
--   This is the upper-interval conjunct of Oppermann's conjecture (1882): the interval $(n^2,n(n+1))$ always contains a prime. The assertion is open for general $n$; it implies Legendre's conjecture for $n>1$ because $n^2+n<(n+1)^2$.
--
--   **Formalization Note** $n^2+n$ denotes ordinary natural-number addition; set membership $q\in Ioo(a,b)$ means $a<q\wedge q<b$.
-- source:
--   L. Oppermann, "Om vor Kundskab om Primtallenes Mængde mellem givne Grændser", Oversigt over det Kongelige Danske Videnskabernes Selskabs Forhandlinger (1882), 169--179; https://en.wikipedia.org/wiki/Oppermann%27s_conjecture. This is the upper interval conjunct of the Prove2Me parent theorem `OppermannConjecture.oppermann`.

import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Order.Interval.Set.Basic

open Set

namespace OppermannConjecture

theorem upper (n : ℕ) (h : n > 1) :
    ∃ q : ℕ, Nat.Prime q ∧ q ∈ Ioo (n ^ 2) (n ^ 2 + n) := by
  sorry

end OppermannConjecture

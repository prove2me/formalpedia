-- Prove2me | Theorems.hex_bf.hex_67.Thm_OppermannConjecture_lower
-- name    : OppermannConjecture.lower
-- status  : Open
-- author  : @Brian Carpenter
-- created : 2026-12-14T03:32:12.428144+00:00
-- url     : https://prove2.me/theorems/bf67ee06-6752-56f6-8624-465ccf2a9f4d
-- title:
--   Oppermann's conjecture - lower interval
-- statement:
--   For every natural number $n>1$ there is a prime $p$ satisfying
--   $$
--   n^2-n < p < n^2.
--   $$
--   This is the lower-interval conjunct of Oppermann's conjecture (1882): the interval $(n(n-1),n^2)$ always contains a prime. The assertion is open for general $n$; together with the corresponding upper-interval assertion it implies Legendre's conjecture.
--
--   **Formalization Note** $n^2-n$ denotes natural-number subtraction, which equals $n(n-1)$ for $n>1$. Set membership $p\in Ioo(a,b)$ means $a<p\wedge p<b$.
-- source:
--   L. Oppermann, "Om vor Kundskab om Primtallenes Mængde mellem givne Grændser", Oversigt over det Kongelige Danske Videnskabernes Selskabs Forhandlinger (1882), 169--179; https://en.wikipedia.org/wiki/Oppermann%27s_conjecture. This is the lower interval conjunct of the Prove2Me parent theorem `OppermannConjecture.oppermann`.

import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Order.Interval.Set.Basic

open Set

namespace OppermannConjecture

theorem lower (n : ℕ) (h : n > 1) :
    ∃ p : ℕ, Nat.Prime p ∧ p ∈ Ioo (n ^ 2 - n) (n ^ 2) := by
  sorry

end OppermannConjecture

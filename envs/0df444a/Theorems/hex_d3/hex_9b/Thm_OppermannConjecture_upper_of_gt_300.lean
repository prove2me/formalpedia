-- Prove2me | Theorems.hex_d3.hex_9b.Thm_OppermannConjecture_upper_of_gt_300
-- name    : OppermannConjecture.upper_of_gt_300
-- status  : Open
-- author  : @Brian Carpenter
-- created : 2026-12-14T03:51:17.235246+00:00
-- url     : https://prove2.me/theorems/d39b5623-ea2e-5453-91ec-89bf1bc6e708
-- title:
--   Oppermann's conjecture - upper interval, n > 300
-- statement:
--   For every natural number $n>300$ there is a prime $q$ satisfying
--   $$
--   n^2 < q < n^2+n.
--   $$
--   This is the tail of the upper half of Oppermann's conjecture (1882), beyond the range already certified by `LefebvreVariations.oppermann_of_le_300` (which covers $2\le n\le 300$). It is open; it does not address $n\le 300$, which is proved separately.
--
--   **Formalization Note** $n^2+n$ denotes ordinary natural-number addition; set membership $q\in Ioo(a,b)$ means $a<q\wedge q<b$.
-- source:
--   L. Oppermann, "Om vor Kundskab om Primtallenes Mængde mellem givne Grændser", Oversigt over det Kongelige Danske Videnskabernes Selskabs Forhandlinger (1882), 169--179; https://en.wikipedia.org/wiki/Oppermann%27s_conjecture. Tail of the upper-interval conjunct of the Prove2Me theorem `OppermannConjecture.upper`, beyond the certified range of `LefebvreVariations.oppermann_of_le_300`.

import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Order.Interval.Set.Basic

open Set

namespace OppermannConjecture

theorem upper_of_gt_300 (n : ℕ) (hn : n > 300) :
    ∃ q : ℕ, Nat.Prime q ∧ q ∈ Ioo (n ^ 2) (n ^ 2 + n) := by
  sorry

end OppermannConjecture

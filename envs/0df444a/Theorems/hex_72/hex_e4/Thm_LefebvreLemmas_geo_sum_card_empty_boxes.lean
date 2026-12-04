-- Prove2me | Theorems.hex_72.hex_e4.Thm_LefebvreLemmas_geo_sum_card_empty_boxes
-- name    : LefebvreLemmas.geo_sum_card_empty_boxes
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:36:02.982603+00:00
-- url     : https://prove2.me/theorems/72e457bb-de92-532b-a1e4-df86534e0465
-- title:
--   Expected empty boxes
-- statement:
--   For all $n,m\ge0$,
--   $$\sum_{f:[n]\to[m]}\#\{\,j\in[m]: j\notin f([n])\,\} = m\,(m-1)^n .$$
--   Equivalently, when $n$ balls are thrown independently and uniformly into $m\ge1$ boxes, the expected number of empty boxes is $m(1-\tfrac1m)^n$.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original formalization; folklore (classical occupancy problem, linearity of expectation).

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas

/-- Occupancy: summing, over all `m^n` placements `f : Fin n → Fin m` of `n` balls into `m` boxes, the number of empty boxes gives `m (m - 1)^n`; i.e. the expected number of empty boxes is `m (1 - 1/m)^n`. -/
theorem geo_sum_card_empty_boxes (n m : ℕ) :
    ∑ f : Fin n → Fin m, (Finset.univ.filter (fun j => ∀ i, f i ≠ j)).card = m * (m - 1) ^ n := by
  sorry

end LefebvreLemmas

-- Prove2me | Theorems.hex_c2.hex_9e.Thm_LefebvreLemmas_geo_steinitz_dimension_one
-- name    : LefebvreLemmas.geo_steinitz_dimension_one
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:36:35.327522+00:00
-- url     : https://prove2.me/theorems/c29e92b2-643b-55fd-851a-59ece776663c
-- title:
--   Steinitz lemma dimension one
-- statement:
--   Let $x_1,\dots,x_m\in[-1,1]$ with $\sum_i x_i=0$. Then there is a permutation $\pi$ of $\{1,\dots,m\}$ such that
--   $$\Big|\sum_{i=1}^k x_{\pi(i)}\Big|\le1\qquad\text{for every }k .$$
--   (Greedy: add a nonpositive term when the current partial sum is $\ge0$, a nonnegative one otherwise.)
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original formalization; folklore (one-dimensional case of the Steinitz lemma, E. Steinitz, J. reine angew. Math. 143 (1913); cited from memory).

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas

/-- Steinitz lemma in dimension one: a finite list of reals in `[-1, 1]` with sum `0` can be reordered so that every partial sum lies in `[-1, 1]`. -/
theorem geo_steinitz_dimension_one (l : List ℝ) (hl : ∀ x ∈ l, |x| ≤ 1) (hs : l.sum = 0) :
    ∃ l' : List ℝ, l'.Perm l ∧ ∀ k, |(l'.take k).sum| ≤ 1 := by
  sorry

end LefebvreLemmas

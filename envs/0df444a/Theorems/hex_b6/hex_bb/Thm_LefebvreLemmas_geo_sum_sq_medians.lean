-- Prove2me | Theorems.hex_b6.hex_bb.Thm_LefebvreLemmas_geo_sum_sq_medians
-- name    : LefebvreLemmas.geo_sum_sq_medians
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:36:12.231972+00:00
-- url     : https://prove2.me/theorems/b6bb6596-d1dd-5015-9c47-dda36590a83f
-- title:
--   Medians sq sum
-- statement:
--   For any three points $a,b,c$ of a real inner product space,
--   $$\Big\|a-\tfrac{b+c}2\Big\|^2+\Big\|b-\tfrac{c+a}2\Big\|^2+\Big\|c-\tfrac{a+b}2\Big\|^2=\tfrac34\big(\|a-b\|^2+\|b-c\|^2+\|c-a\|^2\big),$$
--   i.e. the squared medians of a triangle sum to $\tfrac34$ of the squared sides.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original formalization; folklore (sum of the three instances of Apollonius's theorem).

import Mathlib

set_option autoImplicit false

open scoped RealInnerProductSpace

universe u

namespace LefebvreLemmas

/-- The sum of the squares of the medians of a triangle is three quarters of the sum of the squares of its sides (in any real inner product space). -/
theorem geo_sum_sq_medians {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a b c : E) :
    ‖a - midpoint ℝ b c‖ ^ 2 + ‖b - midpoint ℝ c a‖ ^ 2 + ‖c - midpoint ℝ a b‖ ^ 2 =
      3 / 4 * (‖a - b‖ ^ 2 + ‖b - c‖ ^ 2 + ‖c - a‖ ^ 2) := by
  sorry

end LefebvreLemmas

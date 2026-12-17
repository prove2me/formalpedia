-- Prove2me | Theorems.hex_6d.hex_d4.Thm_Sublemma_MO_mo_333567
-- name    : Sublemma.MO.mo_333567
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T01:53:21.458728+00:00
-- url     : https://prove2.me/theorems/6dd443b5-4fdd-58dd-b36b-b8dd2c95057b
-- title:
--   A geometric median of three points in the sup norm
-- statement:
--   # A geometric median of three points in the sup norm
--
--   Source: https://mathoverflow.net/questions/333567.
--
--   The default metric on a finite product of real lines is the sup metric.
--   For three points, the optimal value is half their perimeter. The construction
--   below returns an optimizer, and the last equivalence says exactly when the
--   first point itself is optimal. Permuting the input gives the other two tests.
--   For any finite nonempty input, minimizing the sum of the nonnegative radii
--   under the displayed pairwise linear constraints gives the same optimum.
-- source:
--   https://mathoverflow.net/questions/333567.

import Mathlib
import Definitions.hex_e1.hex_65.Def_Sublemma_Rem_mo_333567

set_option autoImplicit false

open Problem

namespace Sublemma.MO
theorem mo_333567 :
    (∀ m d : ℕ, ∀ v : Fin (m+1) → Fin d → ℝ, ∀ r : Fin (m+1) → ℝ,
      (∀ i, 0 ≤ r i) →
      ((∀ i j, dist (v i) (v j) ≤ r i + r j) ↔
       (∀ i, dist (boxCenter v r) (v i) ≤ r i))) ∧
    (∀ d : ℕ, ∀ a b c : Fin d → ℝ,
      cost3 a b c (center3 a b c) = (dist a b + dist a c + dist b c) / 2 ∧
      (∀ x, cost3 a b c (center3 a b c) ≤ cost3 a b c x) ∧
      ((∀ x, cost3 a b c a ≤ cost3 a b c x) ↔ dist b c = dist a b + dist a c)) := by sorry
end Sublemma.MO

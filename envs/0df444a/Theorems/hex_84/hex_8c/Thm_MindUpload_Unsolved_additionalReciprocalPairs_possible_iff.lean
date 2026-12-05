-- Prove2me | Theorems.hex_84.hex_8c.Thm_MindUpload_Unsolved_additionalReciprocalPairs_possible_iff
-- name    : MindUpload.Unsolved.additionalReciprocalPairs_possible_iff
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-05T02:34:31.980825+00:00
-- url     : https://prove2.me/theorems/848c74b0-4a27-558f-bb07-98d9be7c4f99
-- title:
--   Sharp reciprocal-response counts with a fixed number of missing positives
-- statement:
--   Consider the off-diagonal ordered pairs in a stimulation matrix. Each direction is known positive, known nonpositive (including a measured zero that fails the positive criterion), or unknown. Call an unordered pair reciprocal if both its directions are positive. Count only additional reciprocal pairs beyond those already known to be reciprocal. A pair with a missing direction is in exactly one of these disjoint classes: $c$ pairs with one known positive and one unknown direction; $u$ pairs with two unknown directions; and pairs with a known nonpositive direction, which have altogether $d$ unknown slots and cannot become reciprocal.
--
--   Suppose that exactly $p$ of the unknown slots are positive in a hypothetical completion. Prove that the attainable integers $r$ of additional reciprocal pairs are exactly those in the interval
--   $$
--   \max(0,p-u-d) \ \le r \ \le \min\!\left\{c+u,\ p,\ \left\lfloor\frac{p+c}{2}\right\rfloor\right\}.
--   $$
--   The interval may be empty. In the count model, $x$ counts completed reciprocal pairs in the first class, $y$ counts completed reciprocal pairs in the second class, $z$ counts second-class pairs with exactly one positive direction, and $w$ counts positive blocked slots. No positive status is inferred merely because a value is missing; the result is a finite sensitivity analysis for an externally specified total $p$, not a biological reciprocity estimate.
-- source:
--   https://mind-upload.com/projects/unsolved/

import Mathlib.Data.Nat.Basic

namespace MindUpload.Unsolved

theorem additionalReciprocalPairs_possible_iff
    (oneAway bothUnknown blockedSlots missingPositives extraReciprocal : ℕ) :
    (∃ x y z w : ℕ,
      x ≤ oneAway ∧ y + z ≤ bothUnknown ∧ w ≤ blockedSlots ∧
      x + y = extraReciprocal ∧ x + 2 * y + z + w = missingPositives) ↔
    missingPositives - (bothUnknown + blockedSlots) ≤ extraReciprocal ∧
    extraReciprocal ≤ min (oneAway + bothUnknown)
      (min missingPositives ((missingPositives + oneAway) / 2)) := by sorry
end MindUpload.Unsolved

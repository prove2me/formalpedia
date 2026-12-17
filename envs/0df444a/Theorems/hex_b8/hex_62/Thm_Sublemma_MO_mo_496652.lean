-- Prove2me | Theorems.hex_b8.hex_62.Thm_Sublemma_MO_mo_496652
-- name    : Sublemma.MO.mo_496652
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T03:01:26.07328+00:00
-- url     : https://prove2.me/theorems/b8629523-a08c-5a1b-8728-32fc01d81de4
-- title:
--   Sublemma.MO.mo_496652
-- statement:
--   Split the supplied prime powers of N into two groups with products A and B.
--   Enumerate divisors of each group from exponent tuples, sorting the first list in
--   increasing order and the second in decreasing order. The scan returns the largest
--   product at most √N and its number of product comparisons. For divisor counts
--   u = τ(A), v = τ(B), sorting takes O(u log u + v log v) comparisons, the scan
--   at most u + v. A balanced split avoids enumerating τ(N) products. Divisor
--   complementation reverses order, so the two divisors bracketing √N with no
--   intervening divisor are the middle pair (coincident if N is a square).
--   Source: https://mathoverflow.net/questions/496652
-- source:
--   https://mathoverflow.net/questions/496652

import Mathlib
import Definitions.hex_bb.hex_0e.Def_Sublemma_Rem_mo_496652

set_option autoImplicit false

open Problem

namespace Sublemma.MO
theorem mo_496652 : ∀ (A B : ℕ) (L R : List ℕ), 0 < A → 0 < B →
    L.Pairwise (· ≤ ·) → R.Pairwise (· ≥ ·) →
    (∀ u, u ∈ L ↔ u ∣ A) → (∀ v, v ∈ R ↔ v ∣ B) →
    let N := A*B
    let result := scan N.sqrt L R
    let lo := result.1
    let hi := N/lo
    lo ∣ N ∧ hi ∣ N ∧ lo*hi = N ∧ lo^2 ≤ N ∧ N ≤ hi^2 ∧
      (∀ d, d ∣ N → d ≤ lo ∨ hi ≤ d) ∧ result.2 ≤ L.length + R.length := by sorry
end Sublemma.MO

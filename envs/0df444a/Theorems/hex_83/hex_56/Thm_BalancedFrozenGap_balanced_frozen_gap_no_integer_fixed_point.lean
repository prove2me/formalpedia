-- Prove2me | Theorems.hex_83.hex_56.Thm_BalancedFrozenGap_balanced_frozen_gap_no_integer_fixed_point
-- name    : BalancedFrozenGap.balanced_frozen_gap_no_integer_fixed_point
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-29T00:00:33.415673+00:00
-- url     : https://prove2.me/theorems/8356e313-579f-42be-8d7f-75f9704959f8
-- title:
--   Balanced frozen-gap words have no integral fixed point
-- statement:
--   Let $F_1(x)=(2187x+189)/2048$ and $F_2(x)=(59049x+5103)/65536$. For every $n\ge1$, every $a$ with $0\le a\le n$ and every intercept $r$, the composite of the $F_i$ along the mechanical (cyclically balanced) word of length $n$, slope $a/n$ and intercept $r$ has no integer fixed point. Writing the composite as $x\mapsto(3^p x+B)/2^K$, this says $2^K-3^p$ never divides $B$; it covers constant words, proper powers and all rotations. Consequently no integer periodic orbit of the frozen-gap system, positive or negative, follows a balanced word. The proof uses the rotation and adjacent-interchange cancellation (rotations of a primitive mechanical word differ by one adjacent swap $12\leftrightarrow21$, changing $B$ by $35$ times a unit) and the elementary bound $|2^K-3^p|>35$.
-- source:
--   Collatz frozen-gap project (private), balanced-word note; method after K. Knight, Collatz high cycles do not exist, Discrete Math. 349 (2026), 114812, and rStation paper 4 v1 (Mahler), Theorem 3(4).

import Mathlib
import Definitions.hex_c9.hex_13.Def_FrozenGapBalancedWords

namespace BalancedFrozenGap
theorem balanced_frozen_gap_no_integer_fixed_point (n a r : ℕ) (hn : 0 < n) (ha : a ≤ n) :
    ¬ ∃ x : ℤ, wordMap (mech a n r) (x : ℚ) = x := by sorry
end BalancedFrozenGap

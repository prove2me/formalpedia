-- Prove2me | Theorems.hex_a8.hex_08.Thm_Erdos195_second_step_old_pair_of_ne_level
-- name    : Erdos195.second_step_old_pair_of_ne_level
-- status  : Proved
-- author  : @Ethan Cheung Wang
-- created : 2026-12-15T04:32:15.158466+00:00
-- url     : https://prove2.me/theorems/a808f4a8-ff24-5a7c-818c-1f45775f9479
-- title:
--   Off-level blockers of the second backward step are always old pairs of $T$
-- statement:
--   Refines `Erdos195.second_step_failure_levels` (milestone #161). Let $a \ne b$, $w = 3b - 2a$, $t = 2b - a$, and $k = \nu_2(b - a)$. Suppose $(a', b')$ is an in-order pair of $T \cdot w$ conflicting with $(x, t)$ at level $j = \nu_2(b' - a') = \nu_2(t - x)$, same residue $a' \equiv x \pmod{2^j}$, and opposite bit $\mathrm{bit}_j(b') \ne \mathrm{bit}_j(t)$. If $j \ne k$ (i.e., either Case 1 $j > k$ or Case 3 $j < k$), then $(a', b')$ must be an **old** pair of $T$: both $a' \in T$ and $b' \in T$.
-- source:
--   Erdős Problem 195 (https://www.erdosproblems.com/195); tree-witness sink-step framework (refinement of milestones #160 and #161)

import Mathlib
import Definitions.hex_ee.hex_c7.Def_Erdos195_tree

namespace Erdos195

theorem second_step_old_pair_of_ne_level (T : List ℤ) (a b x a' b' : ℤ)
    (hab : a ≠ b) (ha' : a' ∈ T ++ [3 * b - 2 * a]) (hb' : b' ∈ T ++ [3 * b - 2 * a])
    (hi' : (T ++ [3 * b - 2 * a]).idxOf a' < (T ++ [3 * b - 2 * a]).idxOf b')
    (hval : padicValInt 2 (b' - a') = padicValInt 2 ((2 * b - a) - x))
    (hmod : a' % 2 ^ padicValInt 2 (b' - a') = x % 2 ^ padicValInt 2 (b' - a'))
    (hbit : ¬ (bitOne b' (padicValInt 2 (b' - a')) ↔ bitOne (2 * b - a) (padicValInt 2 (b' - a'))))
    (hne_k : padicValInt 2 (b' - a') ≠ padicValInt 2 (b - a)) :
    a' ∈ T ∧ b' ∈ T := by sorry

end Erdos195

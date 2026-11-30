-- Prove2me | Theorems.hex_61.hex_a1.Thm_ChenCapacityTerminals_Exact_AppB_bridge_leaves_force_mark
-- name    : ChenCapacityTerminals.Exact.AppB.bridge_leaves_force_mark
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T04:00:16.251052+00:00
-- url     : https://prove2.me/theorems/61a155a0-55af-531c-9f6d-e530a1452040
-- title:
--   Proposition B.1: with normalized masses a bridge leaf retains 2 or 3 units, and $10d$ leaves exceed $3d$
-- statement:
--   This is the normalized-mass case of the bridge marks in the proof of Proposition B.1 ("The separator marks"): "Each bridge leaf retains at most three units and the $10d$ leaves together force a mark."
--
--   Each bridge leaf has indegree $33$: its heavy arc from the bridge plus $32$ unit circulant arcs. Its normalized mass (Section 4.1) is therefore
--   $$a=1+\Big\lceil\frac{33\,n}{M}\Big\rceil .$$
--   Let $n,d\ge1$ and $M>18n$, as in the construction. Then:
--   1. every bridge leaf has normalized mass $2\le a\le3$;
--   2. the $10d$ leaves of one bridge together retain more than the separator threshold $3d$:
--   $$3d<10d\cdot a .$$
--
--   So in postorder each bridge is marked, and it passes zero mass to its parent.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Appendix B, proof of Proposition B.1, paragraph 'The separator marks': 'Each bridge leaf retains at most three units and the 10d leaves together force a mark', with M/n > 18.

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace ChenCapacityTerminals.Exact.AppB

theorem bridge_leaves_force_mark (n M d : ℕ) (hn : 1 ≤ n) (hM1 : 18 * n < M) (hd : 1 ≤ d) :
    -- a bridge leaf has indegree 1 + 32 = 33 (its heavy parent arc and 32 circulant arcs);
    -- its normalized mass a = 1 + ⌈33 n / M⌉ is two or three ...
    2 ≤ 1 + ⌈(n : ℝ) * 33 / M⌉₊ ∧ 1 + ⌈(n : ℝ) * 33 / M⌉₊ ≤ 3 ∧
    -- ... so the 10 d leaves of a bridge retain more than the threshold 3d and force a mark
    3 * d < 10 * d * (1 + ⌈(n : ℝ) * 33 / M⌉₊) := by sorry

end ChenCapacityTerminals.Exact.AppB

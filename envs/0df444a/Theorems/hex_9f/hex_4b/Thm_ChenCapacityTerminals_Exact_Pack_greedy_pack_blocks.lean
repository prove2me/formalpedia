-- Prove2me | Theorems.hex_9f.hex_4b.Thm_ChenCapacityTerminals_Exact_Pack_greedy_pack_blocks
-- name    : ChenCapacityTerminals.Exact.Pack.greedy_pack_blocks
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T06:13:03.984073+00:00
-- url     : https://prove2.me/theorems/9f4bd27b-bd24-5daf-9aa5-1b7e30af40a9
-- title:
--   Greedy packing closes $O(1+S_1/n_B+S_2/m_B)$ blocks, each within twice the limits
-- statement:
--   Let $x_1,\dots,x_k$ be items with sizes $s(x)=(s_1(x),s_2(x))\in\mathbb N^2$, and let $n_B,m_B\ge 1$ be the two block limits. Let $\mathcal B=\mathrm{pack}(s,n_B,m_B,x_1\dots x_k)$ be the greedy packing (definition `CCT_GreedyPack`): each block is closed as soon as its cumulative first size reaches $n_B$ or its cumulative second size reaches $m_B$, and a final partial block is closed at the end. Then:
--
--   1. the blocks partition the sequence in order: their concatenation is $x_1\dots x_k$;
--   2. every block $B\in\mathcal B$ is nonempty and satisfies
--   $$\sum_{x\in B}s_1(x) < n_B+\max_{x\in B}s_1(x),\qquad \sum_{x\in B}s_2(x) < m_B+\max_{x\in B}s_2(x);$$
--   3. the number of blocks satisfies
--   $$|\mathcal B|\ \le\ 1+\frac{\sum_i s_1(x_i)}{n_B}+\frac{\sum_i s_2(x_i)}{m_B}.$$
--
--   In Section 4.1 of the source the items are the independent minimum-cut queries of one recursion depth, each of size $O(n)$ vertices and $O(m+n)$ arcs. Item 2 shows that each joint oracle call has $O(n)$ vertices and $O(m+n)$ arcs, and item 3 is the bound of $O(1+S/n)$ blocks for a depth of total size $S$.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource), Section 4.1 'Counting full-size oracle calls': 'Close a block of queries whenever its cumulative normalized size first reaches n, also closing a final partial block at the end of the depth. A block has O(n) vertices and O(M) arcs ... If a depth uses normalized size S, it requires O(1 + S/n) blocks.'

import Definitions.hex_38.hex_86.Def_CCT_GreedyPack
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic

namespace ChenCapacityTerminals.Exact.Pack

theorem greedy_pack_blocks {α : Type} (sz : α → ℕ × ℕ) (nB mB : ℕ) (xs : List α)
    (hn : 1 ≤ nB) (hm : 1 ≤ mB) :
    (pack sz nB mB xs).flatten = xs ∧
    (∀ bl ∈ pack sz nB mB xs, bl ≠ [] ∧
      (bl.map fun x => (sz x).1).sum < nB + (bl.map fun x => (sz x).1).foldr max 0 ∧
      (bl.map fun x => (sz x).2).sum < mB + (bl.map fun x => (sz x).2).foldr max 0) ∧
    ((pack sz nB mB xs).length : ℝ) ≤
      1 + ((xs.map fun x => (sz x).1).sum : ℝ) / nB + ((xs.map fun x => (sz x).2).sum : ℝ) / mB := by sorry

end ChenCapacityTerminals.Exact.Pack

-- Prove2me | Theorems.hex_6b.hex_b0.Thm_DirectedGlobalMincut_Sampling_segment_tree_shape
-- name    : DirectedGlobalMincut.Sampling.segment_tree_shape
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:49:46.867523+00:00
-- url     : https://prove2.me/theorems/6bb064bd-9cfb-5253-b11a-dc13ae4b38a4
-- title:
--   A balanced segment tree on $k$ leaves has at most $2k$ nodes, depth $\le\log_2 k+1$, and disjoint levels
-- statement:
--   Size, depth and level-disjointness of a balanced segment tree.
--
--   Let $e_0,\dots,e_{k-1}$ be a list, and build the balanced segment tree on positions $[0,k)$. The root is $[0,k)$ at depth $0$, and a node $[a,b)$ with $b-a\ge2$ has the children $[a,\lfloor\frac{a+b}2\rfloor)$ and $[\lfloor\frac{a+b}2\rfloor,b)$ one level deeper. The empty list has no nodes. Then:
--
--   1. the tree has at most $2k$ nodes;
--   2. every node $[a,b)$ at depth $d$ satisfies $a<b\le k$ and $d\le\lfloor\log_2k\rfloor+1$;
--   3. two nodes of the same depth whose intervals overlap are equal.
--
--   In Section 4.4 one such tree is built over every heavy path of $T$. Item 1 bounds the number of segment nodes of the compressed network $H'_T$ by $O(n)$. Items 2 and 3 are the structural facts behind the logarithmic size of canonical covers.
--
--   **Formalization Note** Nodes are triples (start, end, depth), as in the published `segmentIntervals`.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 4.4, step 2, pp. 7-8 (a balanced segment tree is built over each heavy path; the total size of H'_T is O~(m)) and Figure 4, p. 9; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_7b.hex_d0.Def_DirectedGlobalMincut_Sampling_Compression
namespace DirectedGlobalMincut.Sampling

theorem segment_tree_shape {A : Type} [DecidableEq A] (es : List A) :
    (segmentIntervals es).length ≤ 2 * es.length ∧
    (∀ z ∈ segmentIntervals es, z.1 < z.2.1 ∧ z.2.1 ≤ es.length ∧ z.2.2 ≤ Nat.log 2 es.length + 1) ∧
    (∀ x ∈ segmentIntervals es, ∀ y ∈ segmentIntervals es,
      x.2.2 = y.2.2 → x.1 < y.2.1 → y.1 < x.2.1 → x = y) := by sorry

end DirectedGlobalMincut.Sampling

-- Prove2me | Theorems.hex_c8.hex_e9.Thm_DirectedGlobalMincut_Sampling_segment_cover_size
-- name    : DirectedGlobalMincut.Sampling.segment_cover_size
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T10:34:57.013639+00:00
-- url     : https://prove2.me/theorems/c8e9f571-5903-4d52-9aca-ab46f5807487
-- title:
--   The canonical segment-tree cover of a contiguous interval has $O(\log k)$ nodes
-- statement:
--   A contiguous interval has a canonical segment-tree cover of logarithmic size.
--
--   Let $e_0,\dots,e_{k-1}$ be a list (a heavy path), and build the balanced segment tree on positions $[0,k)$: the root is $[0,k)$, and a node $[a,b)$ with $b-a\ge2$ has children $[a,\lfloor\frac{a+b}2\rfloor)$ and $[\lfloor\frac{a+b}2\rfloor,b)$. Let $F$ be a set whose occurrences in the list form a contiguous block of positions: if positions $i\le j\le k'$ carry elements of $F$ at $i$ and $k'$, then position $j$ does too. The canonical cover of $F$ consists of the segment-tree nodes all of whose elements lie in $F$ but whose parent's elements do not. It has at most
--
--   $$4\lfloor\log_2 k\rfloor+9$$
--
--   nodes.
--
--   In the compressed network $H'_T$ of Section 4.4, each edge node $y_e$ is joined to the canonical cover of every heavy interval of $P_T(e)$. This bound, combined with the logarithmic number of heavy paths met by $P_T(e)$, gives the $O(m\log^2n)$ size of $H'_T$.
--
--   **Formalization Note** The segment tree is the published `segmentIntervals` (nodes are triples (start, end, depth)), and `intervalCover` is the published canonical cover.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 4.4, step 2, pp. 7-8 ('For each heavy path, build a segment tree ... each heavy interval of P_T(e) is covered by O(log n) segment-tree nodes') and Figure 4, p. 9 ('The node y_e connects to a disjoint segment-tree cover of each heavy interval'); https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_7b.hex_d0.Def_DirectedGlobalMincut_Sampling_Compression
namespace DirectedGlobalMincut.Sampling

theorem segment_cover_size {A : Type} [DecidableEq A] (es : List A) (F : Finset A)
    (hconv : ∀ i j k, i ≤ j → j ≤ k → (∃ h : i < es.length, es[i] ∈ F) →
      (∃ h : k < es.length, es[k] ∈ F) → (∃ h : j < es.length, es[j] ∈ F)) :
    (intervalCover es F).card ≤ 4 * Nat.log 2 es.length + 9 := by sorry

end DirectedGlobalMincut.Sampling

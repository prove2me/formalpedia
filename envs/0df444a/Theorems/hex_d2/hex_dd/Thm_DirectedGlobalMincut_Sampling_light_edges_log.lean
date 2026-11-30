-- Prove2me | Theorems.hex_d2.hex_dd.Thm_DirectedGlobalMincut_Sampling_light_edges_log
-- name    : DirectedGlobalMincut.Sampling.light_edges_log
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T10:22:04.820429+00:00
-- url     : https://prove2.me/theorems/d2dd26ba-8388-4da0-9b7c-a498cf8c8395
-- title:
--   A root path of a heavy-light decomposition has at most $\log_2 n$ light edges
-- statement:
--   Root paths contain logarithmically many light edges.
--
--   Let $T$ be a spanning $r$-arborescence of a graph with $n$ vertices. Call a tree arc $f$ heavy if the subtree below $\mathrm{head}(f)$ contains more than half of the vertices of the subtree below $\mathrm{tail}(f)$, and light otherwise. For every vertex $x$, the tree path from $r$ to $x$ contains at most $\lfloor\log_2 n\rfloor$ light arcs:
--
--   $$\#\{f\in T:\ f\text{ light},\ \mathrm{head}(f)\text{ is an ancestor of }x\}\le\lfloor\log_2 n\rfloor .$$
--
--   Each light arc at least halves the subtree size along the path. This is the key property of the heavy-light decomposition [ST81] in Section 4.4: every tree path splits into $O(\log n)$ heavy chains and $O(\log n)$ light arcs, which bounds the number of segment-tree covers per arc of $G$ in the compressed network $H'_T$.
--
--   **Formalization Note** "Heavy" is the published `heavyEdges` (strictly more than half); ancestors include $x$ itself.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 4.4, step 1, p. 7: 'Compute a heavy-light decomposition of the tree T. The key property is that each path in T can be decomposed into O(log n) heavy paths and O(log n) total intermediate light edges' [ST81]; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_7b.hex_d0.Def_DirectedGlobalMincut_Sampling_Compression
open Classical
namespace DirectedGlobalMincut.Sampling

theorem light_edges_log {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (hT : IsTree G r T) (x : Fin n) :
    (T.filter (fun f => f ∉ heavyEdges G T ∧
      Relation.ReflTransGen (fun x y => ∃ a ∈ T, G.tail a = x ∧ G.head a = y) (G.head f) x)).card ≤
      Nat.log 2 n := by sorry

end DirectedGlobalMincut.Sampling

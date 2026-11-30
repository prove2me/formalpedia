-- Prove2me | Theorems.hex_68.hex_5a.Thm_DirectedGlobalMincut_Sampling_tree_swap
-- name    : DirectedGlobalMincut.Sampling.tree_swap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T07:12:29.406531+00:00
-- url     : https://prove2.me/theorems/685a584d-9d21-4c4c-921a-81df4ded0e63
-- title:
--   Swap $f$ for $e$ keeps $T$ spanning iff $f\in P_T(e)$
-- statement:
--   Fundamental-cycle swaps in a spanning arborescence.
--
--   Let $G$ be a directed graph, $T$ a spanning $r$-arborescence, $f\in T$ a tree arc and $e\notin T$ an arc. For an arc $e=(u,v)$, let $P_T(e)$ be the set of tree arcs on the unique undirected $u$–$v$ path in $T$ (the rest of the fundamental cycle of $e$). Then the arc set $(T\cup\{e\})\setminus\{f\}$ is spanning, i.e. connects all vertices when arc directions are ignored, if and only if
--
--   $$f\in P_T(e).$$
--
--   This is the swap interpretation of the auxiliary network $H_T$ in Section 4.1: flow from $y_e$ to $t_f$ is allowed exactly for the pairs $(e,f)$ with $f\in P_T(e)$, the pairs for which $e$ can substitute for $f$.
--
--   **Formalization Note** Spanning is `UndirectedReach` between every pair of vertices; $P_T(e)$ is `pathEdges G T e`, the tree arcs whose deletion disconnects the endpoints of $e$. For a loop $e$, both sides are false.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 4.1, p. 6: 'consider the problem of attempting to construct a new arborescence from T where edge f in T is replaced by some other edge e in E. For (T u {e}) \ {f} to remain spanning, f must belong to P_T(e), and each f in P_T(e) gives a valid swap'; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
namespace DirectedGlobalMincut.Sampling

theorem tree_swap {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (hT : IsTree G r T) (e f : Fin m) (hf : f ∈ T) (he : e ∉ T) :
    (∀ u v, UndirectedReach G (insert e (T.erase f)) u v) ↔ f ∈ pathEdges G T e := by sorry

end DirectedGlobalMincut.Sampling

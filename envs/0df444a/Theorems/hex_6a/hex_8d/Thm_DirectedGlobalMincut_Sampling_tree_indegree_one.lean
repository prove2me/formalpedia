-- Prove2me | Theorems.hex_6a.hex_8d.Thm_DirectedGlobalMincut_Sampling_tree_indegree_one
-- name    : DirectedGlobalMincut.Sampling.tree_indegree_one
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T17:42:19.775755+00:00
-- url     : https://prove2.me/theorems/6a8d9ff7-5c79-4e8e-a74e-c1ecd5adfb6e
-- title:
--   Spanning arborescences: in-degree exactly 1 at every non-root vertex, 0 at the root
-- statement:
--   In a spanning arborescence, every non-root vertex has in-degree exactly one.
--
--   Let $G=(V,E)$ be a digraph with root $r$, and let $T$ be a spanning $r$-arborescence of $G$ (`IsTree`). Then:
--
--   1. $T\subseteq E$;
--   2. no arc of $T$ has head $r$;
--   3. for every vertex $v\ne r$, exactly one arc of $T$ has head $v$.
--
--   This is the defining local property of out-arborescences, derived here from the platform's notion of arborescence. It is the basic fact behind the counts `tree_card` ($|T|=n-1$) and `tree_arcs_count_identity`, and behind the description of the arborescence polytope by in-degree constraints.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 2 (spanning r-arborescences, p. 2): every non-root vertex has exactly one entering arc in a spanning arborescence, no arc enters the root, and all arcs belong to G; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem tree_indegree_one {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (hT : IsTree G r T) :
    T ⊆ G.arcs ∧ (∀ e ∈ T, G.head e ≠ r) ∧
      ∀ v, v ≠ r → (T.filter (fun e => G.head e = v)).card = 1 := by sorry

end DirectedGlobalMincut.Sampling

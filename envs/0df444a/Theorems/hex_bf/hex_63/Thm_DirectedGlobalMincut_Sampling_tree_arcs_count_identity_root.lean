-- Prove2me | Theorems.hex_bf.hex_63.Thm_DirectedGlobalMincut_Sampling_tree_arcs_count_identity_root
-- name    : DirectedGlobalMincut.Sampling.tree_arcs_count_identity_root
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T17:55:21.20749+00:00
-- url     : https://prove2.me/theorems/bf63da0a-9c26-5c5f-b92f-fd0154797d31
-- title:
--   $|T\cap\delta^-(S)|+|T\cap E(S)|+1=|S|$ when $r\in S$
-- statement:
--   Tree arcs entering a set containing the root, plus those inside it, number one less than its size.
--
--   Let $G=(V,E)$ be a digraph with root $r$, let $T$ be a spanning $r$-arborescence, and let $S\subseteq V$ with $r\in S$. Writing $E(S)$ for the set of arcs with both endpoints in $S$,
--   $$|T\cap\delta^-(S)|+|T\cap E(S)|+1=|S| .$$
--
--   This complements `tree_arcs_count_identity`, which treats the case $r\notin S$ (there the sum equals $|S|$). The root has no entering tree arc, while every other vertex of $S$ has exactly one (`tree_indegree_one`). With $S=V$ it recovers $|T|=n-1$. In general it shows that $T\cap E(S)$ spans $S$ as an arborescence exactly when no tree arc enters $S$.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 2 (spanning r-arborescences, p. 2); exact count of tree arcs entering and inside a vertex set containing the root; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem tree_arcs_count_identity_root {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (hT : IsTree G r T) (S : Finset (Fin n)) (hr : r ∈ S) :
    (T ∩ G.enteringArcs S).card +
      (T.filter (fun f => G.tail f ∈ S ∧ G.head f ∈ S)).card + 1 = S.card := by sorry

end DirectedGlobalMincut.Sampling

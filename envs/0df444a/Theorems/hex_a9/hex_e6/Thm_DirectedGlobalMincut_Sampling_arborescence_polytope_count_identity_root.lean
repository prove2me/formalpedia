-- Prove2me | Theorems.hex_a9.hex_e6.Thm_DirectedGlobalMincut_Sampling_arborescence_polytope_count_identity_root
-- name    : DirectedGlobalMincut.Sampling.arborescence_polytope_count_identity_root
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:43:23.406125+00:00
-- url     : https://prove2.me/theorems/a9e669c1-92ea-5139-a1e0-f0f4d40b8db2
-- title:
--   On $A_r$: $x(\delta^-(S))+x(E(S))=|S|-1$ for $r\in S$
-- statement:
--   A linear identity on the arborescence polytope for sets containing the root: crossing mass plus inside mass equals $|S|-1$.
--
--   Let $G=(V,E)$ be a digraph with root $r$, and let $A_r$ be the arborescence polytope, the convex hull of the incidence vectors of spanning $r$-arborescences. For every $S\subseteq V$ with $r\in S$ and every $x\in A_r$,
--   $$x(\delta^-(S))+x(E(S))=|S|-1,$$
--   where $E(S)$ is the set of arcs with both endpoints in $S$.
--
--   For integral points this is `tree_arcs_count_identity_root`. The identity is linear, so it extends to $A_r$ by convexity. With $S=V$ it gives $x(E)=n-1$ on $A_r$. Together with `arborescence_polytope_count_identity` (the case $r\notin S$), it gives the crossing mass of every vertex set in terms of the mass inside it.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 2 (arborescence polytope A_r and the crossing value x(delta^-(S)), p. 2-3); linear identity valid on A_r, obtained from the tree count identity by convexity; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem arborescence_polytope_count_identity_root {n m : ℕ} (G : Graph n m) (r : Fin n) (S : Finset (Fin n)) (hr : r ∈ S) :
    ∀ x ∈ arborescencePolytope G r,
      ∑ e ∈ G.enteringArcs S, x e +
        ∑ e ∈ Finset.univ.filter (fun f => G.tail f ∈ S ∧ G.head f ∈ S), x e = (S.card : ℝ) - 1 := by sorry

end DirectedGlobalMincut.Sampling

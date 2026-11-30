-- Prove2me | Theorems.hex_58.hex_45.Thm_DirectedGlobalMincut_Sampling_arborescence_polytope_count_identity
-- name    : DirectedGlobalMincut.Sampling.arborescence_polytope_count_identity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:40:27.31914+00:00
-- url     : https://prove2.me/theorems/5845de58-1ff4-5172-b6bc-de71a3e7771a
-- title:
--   On $A_r$: $x(\delta^-(S))+x(E(S))=|S|$ for $r\notin S$
-- statement:
--   A linear identity on the arborescence polytope: crossing mass plus inside mass equals $|S|$.
--
--   Let $G=(V,E)$ be a digraph with root $r$, and let $A_r$ be the arborescence polytope, the convex hull of the incidence vectors of spanning $r$-arborescences. For every $S\subseteq V\setminus\{r\}$ and every $x\in A_r$,
--   $$x(\delta^-(S))+x(E(S))=|S|,$$
--   where $E(S)$ is the set of arcs with both endpoints in $S$.
--
--   For integral points this is `tree_arcs_count_identity`. The identity is linear, so it extends to $A_r$ by convexity. Consequently, for a random arborescence $T$ with marginals $x$, the expected crossing number of the proof of Theorem 1.1 satisfies
--   $$\mathbb E|T\cap\delta^-(S)|=x(\delta^-(S))=|S|-x(E(S)).$$
--   In particular $x(\delta^-(S))\le|S|$ on $A_r$, because $x\ge0$.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 2 (arborescence polytope A_r and the crossing value x(delta^-(S)), p. 2-3); linear identity valid on A_r, obtained from the tree count identity by convexity; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem arborescence_polytope_count_identity {n m : ℕ} (G : Graph n m) (r : Fin n) (S : Finset (Fin n)) (hr : r ∉ S) :
    ∀ x ∈ arborescencePolytope G r,
      ∑ e ∈ G.enteringArcs S, x e +
        ∑ e ∈ Finset.univ.filter (fun f => G.tail f ∈ S ∧ G.head f ∈ S), x e = (S.card : ℝ) := by sorry

end DirectedGlobalMincut.Sampling

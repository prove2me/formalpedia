-- Prove2me | Theorems.hex_55.hex_f4.Thm_DirectedGlobalMincut_Sampling_arborescence_polytope_subtour
-- name    : DirectedGlobalMincut.Sampling.arborescence_polytope_subtour
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:47:58.899891+00:00
-- url     : https://prove2.me/theorems/55f45d41-8f7c-43ad-bfd3-15cb31af3629
-- title:
--   On $A_r$: $x(E(S))\le|S|-1$, and $x(\delta^-(S))\le|S|$ for $r\notin S$
-- statement:
--   Subtour-elimination and crossing bounds on the arborescence polytope.
--
--   Let $G=(V,E)$ be a digraph with root $r$, and let $A_r$ be the arborescence polytope, the convex hull of the incidence vectors of spanning $r$-arborescences. Let $x\in A_r$ and let $S\subseteq V$ be nonempty. Write $E(S)$ for the set of arcs with both endpoints in $S$ and $\delta^-(S)$ for the set of arcs entering $S$. Then
--
--   1. $$x(E(S))\le|S|-1;$$
--   2. if $r\notin S$, then $$x(\delta^-(S))\le|S| .$$
--
--   Inequality 1 is the subtour-elimination inequality, familiar from Edmonds' description of the arborescence polytope. Inequality 2 bounds the expected crossing number $\mathbb E|T\cap\delta^-(S)|=x(\delta^-(S))$ of a random arborescence $T$ with marginals $x$, which is the quantity controlled in the sampling argument behind Theorem 1.1. Both follow from the count identities `arborescence_polytope_count_identity` and `arborescence_polytope_count_identity_root`, together with nonnegativity and the rooted-cut inequality $x(\delta^-(S))\ge1$ from `arborescence_polytope_valid`.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 2 (arborescence polytope A_r, p. 2-3); subtour-elimination inequality x(E(S)) <= |S|-1 and crossing bound x(delta^-(S)) <= |S| valid on A_r, from the count identities and the rooted-cut inequality; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem arborescence_polytope_subtour {n m : ℕ} (G : Graph n m) (r : Fin n) (x : Fin m → ℝ)
    (hx : x ∈ arborescencePolytope G r) (S : Finset (Fin n)) (hS : S.Nonempty) :
    ∑ e ∈ Finset.univ.filter (fun f => G.tail f ∈ S ∧ G.head f ∈ S), x e ≤ (S.card : ℝ) - 1 ∧
      (r ∉ S → ∑ e ∈ G.enteringArcs S, x e ≤ (S.card : ℝ)) := by sorry

end DirectedGlobalMincut.Sampling

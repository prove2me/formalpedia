-- Prove2me | Theorems.hex_d6.hex_61.Thm_DirectedGlobalMincut_Sampling_dominated_point_tight_min_cut
-- name    : DirectedGlobalMincut.Sampling.dominated_point_tight_min_cut
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:41:14.215529+00:00
-- url     : https://prove2.me/theorems/d6610dc9-8d7d-5dd3-b286-e7bb0080a81c
-- title:
--   $x\in A_r$, $x\le w/\lambda$: $x(\delta^-(S))=1$, $x(E(S))=|S|-1$ on rooted min cuts
-- statement:
--   A point of the arborescence polytope dominated by $w/\lambda$ is tight on every rooted minimum cut.
--
--   Let $G=(V,E)$ be a digraph with root $r$, arc weights $w$, and $\lambda>0$. Let $x\in A_r$, where $A_r$ is the convex hull of the incidence vectors of spanning $r$-arborescences, satisfy
--   $$x_e\le\frac{w_e}{\lambda}\quad\text{for every arc }e .$$
--   Let $S$ be a rooted cut ($S\ne\emptyset$, $r\notin S$) with $w(\delta^-(S))\le\lambda$; for instance, $S$ is a rooted minimum cut and $\lambda$ the rooted connectivity. Then:
--
--   1. $x(\delta^-(S))=1$;
--   2. $x(E(S))=|S|-1$, where $E(S)$ is the set of arcs with both ends in $S$;
--   3. $x_e=w_e/\lambda$ for every $e\in\delta^-(S)$.
--
--   The point $x$ is the average of Edmonds' $\lambda$ disjoint arborescences used in the proof of Theorem 1.1. The statement says that $x$ saturates its domination constraint on every arc entering a rooted minimum cut, and that a random tree with marginals $x$ crosses every rooted minimum cut exactly once in expectation. The slack in the sampling argument therefore comes only from replacing $\lambda$ by its estimate $L$ and from the $2^{-t}(n-1)$ term.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 2, proof of Theorem 1.1 (p. 3): 'By Edmonds' packing theorem ... Their average x in A_r satisfies x_e <= w_e/lambda'; tightness of such x on rooted minimum cuts; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem dominated_point_tight_min_cut {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ) (lam : ℝ) (hlam : 0 < lam)
    (x : Fin m → ℝ) (hx : x ∈ arborescencePolytope G r) (hxw : ∀ e, x e ≤ w e / lam)
    (S : Finset (Fin n)) (hS : IsRootedCut r S) (hmin : ∑ e ∈ G.enteringArcs S, w e ≤ lam) :
    ∑ e ∈ G.enteringArcs S, x e = 1 ∧
      ∑ e ∈ Finset.univ.filter (fun f => G.tail f ∈ S ∧ G.head f ∈ S), x e = (S.card : ℝ) - 1 ∧
      ∀ e ∈ G.enteringArcs S, x e = w e / lam := by sorry

end DirectedGlobalMincut.Sampling

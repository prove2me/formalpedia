-- Prove2me | Theorems.hex_b6.hex_83.Thm_DirectedGlobalMincut_Sampling_arborescence_polytope_valid
-- name    : DirectedGlobalMincut.Sampling.arborescence_polytope_valid
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:28:56.601526+00:00
-- url     : https://prove2.me/theorems/b683babe-9ee7-41d7-88ae-8858b77e16af
-- title:
--   Valid constraints of the arborescence polytope: in-degree 1, mass $n-1$, $x(\delta^{in}(S))\ge1$
-- statement:
--   Valid constraints of the arborescence polytope.
--
--   Let $G$ be a directed graph on $n$ vertices with root $r$, and let $x$ be a point of the arborescence polytope
--   $$\mathcal A_r=\operatorname{conv}\{\mathbf 1_T:\ T\text{ a spanning } r\text{-arborescence of } G\}.$$
--   Then:
--
--   1. $0\le x_e\le1$ for every arc identifier $e$;
--   2. $x_e=0$ for every identifier $e$ that is not an arc of $G$;
--   3. the in-degree constraints hold: $x(\delta^{\mathrm{in}}(r))=0$ and $x(\delta^{\mathrm{in}}(v))=1$ for every $v\ne r$;
--   4. the total mass is $\sum_e x_e=n-1$;
--   5. every rooted cut is covered: $x(\delta^{\mathrm{in}}(S))\ge1$ for every nonempty $S$ with $r\notin S$.
--
--   Each constraint holds for the incidence vector of a single spanning $r$-arborescence and is preserved under convex combinations. The cut-covering inequality is the reason why near-minimum rooted cuts have $x$-weight in $[1,4/3)$ in Theorem 2.1, so that a tree with marginals close to $x$ crosses them about once on average.
--
--   **Formalization Note** In-degrees are sums over all identifiers $e\in\mathrm{Fin}\,m$ with head $v$; by item 2 only actual arcs of $G$ contribute.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 2, definition of the arborescence polytope A_r and its use in Lemma 2.2/Theorem 2.1, p. 2-3 (points of A_r cover every rooted cut: x(delta^in(S)) >= 1); valid inequalities of Edmonds' arborescence polytope [J. Edmonds, Optimum branchings, J. Res. NBS 71B (1967)]; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem arborescence_polytope_valid {n m : ℕ} (G : Graph n m) (r : Fin n) (x : Fin m → ℝ)
    (hx : x ∈ arborescencePolytope G r) :
    (∀ e, 0 ≤ x e ∧ x e ≤ 1) ∧ (∀ e, e ∉ G.arcs → x e = 0) ∧
    (∀ v, ∑ e ∈ Finset.univ.filter (fun e => G.head e = v), x e = if v = r then 0 else 1) ∧
    ∑ e, x e = (n : ℝ) - 1 ∧
    ∀ S, IsRootedCut r S → 1 ≤ ∑ e ∈ G.enteringArcs S, x e := by sorry

end DirectedGlobalMincut.Sampling

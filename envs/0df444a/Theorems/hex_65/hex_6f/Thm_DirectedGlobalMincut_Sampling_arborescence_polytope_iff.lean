-- Prove2me | Theorems.hex_65.hex_6f.Thm_DirectedGlobalMincut_Sampling_arborescence_polytope_iff
-- name    : DirectedGlobalMincut.Sampling.arborescence_polytope_iff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:00:13.103689+00:00
-- url     : https://prove2.me/theorems/656fc9c1-2ddd-582f-b921-b643355bbf2a
-- title:
--   Edmonds: $x\in\mathcal A_r$ iff $x\ge0$, in-degree $1$ off the root ($0$ at $r$), and $x(\delta^{in}(S))\ge1$
-- statement:
--   Linear description of the arborescence polytope (Edmonds).
--
--   Let $G$ be a directed graph with root $r$, and let $\mathcal A_r=\operatorname{conv}\{\mathbf 1_T:\ T\text{ a spanning } r\text{-arborescence of }G\}$. A vector $x\in\mathbb R^{E}$ lies in $\mathcal A_r$ if and only if
--
--   1. $x_e\ge0$ for every arc identifier $e$;
--   2. $x(\delta^{\mathrm{in}}(r))=0$ and $x(\delta^{\mathrm{in}}(v))=1$ for every vertex $v\ne r$;
--   3. $x(\delta^{\mathrm{in}}(S))\ge1$ for every nonempty $S$ with $r\notin S$.
--
--   So the convex hull of arborescences, the object Lemma 2.2 and Theorem 2.1 of the source work with, has an explicit description by in-degree equations and rooted-cut inequalities. In particular, membership $x\in\mathcal A_r$ can be checked through cut conditions alone, without exhibiting a convex decomposition.
--
--   **Formalization Note** In-degrees in item 2 sum over all identifiers $e\in\mathrm{Fin}\,m$ with head $v$; cut weights in item 3 count only arcs of $G$.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 2, definition of the arborescence polytope A_r (convex hull of r-arborescence incidence vectors), p. 2; its linear description (Edmonds 1967/1973): in-degree equations plus rooted-cut inequalities; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem arborescence_polytope_iff {n m : ℕ} (G : Graph n m) (r : Fin n) (x : Fin m → ℝ) :
    x ∈ arborescencePolytope G r ↔
      (∀ e, 0 ≤ x e) ∧
      (∀ v, ∑ e ∈ Finset.univ.filter (fun e => G.head e = v), x e = if v = r then 0 else 1) ∧
      ∀ S, IsRootedCut r S → 1 ≤ ∑ e ∈ G.enteringArcs S, x e := by sorry

end DirectedGlobalMincut.Sampling

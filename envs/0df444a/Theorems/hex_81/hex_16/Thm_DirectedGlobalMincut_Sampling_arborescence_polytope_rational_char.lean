-- Prove2me | Theorems.hex_81.hex_16.Thm_DirectedGlobalMincut_Sampling_arborescence_polytope_rational_char
-- name    : DirectedGlobalMincut.Sampling.arborescence_polytope_rational_char
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:45:09.570932+00:00
-- url     : https://prove2.me/theorems/8116c17c-20b8-562e-9c3e-a185854d4a0b
-- title:
--   Edmonds: $w/k\in\mathcal A_r$ when $w$ has in-degree $k$ and every rooted cut has weight $\ge k$
-- statement:
--   Rational points of the arborescence polytope (Edmonds).
--
--   Let $G$ be a directed graph on $n$ vertices with root $r$, let $k\ge1$, and let $w$ assign a nonnegative integer to every arc identifier. Suppose that
--
--   1. $w$ has in-degree $0$ at $r$ and in-degree $k$ at every other vertex: $w(\delta^{\mathrm{in}}(r))=0$ and $w(\delta^{\mathrm{in}}(v))=k$ for $v\ne r$;
--   2. every rooted cut carries $w$-weight at least $k$: $w(\delta^{\mathrm{in}}_G(S))\ge k$ for every nonempty $S$ with $r\notin S$.
--
--   Then $w/k$ lies in the arborescence polytope:
--   $$\frac wk\in\mathcal A_r=\operatorname{conv}\{\mathbf 1_T:\ T\text{ a spanning } r\text{-arborescence of }G\}.$$
--
--   Together with the valid constraints of $\mathcal A_r$ (in-degree $1$ off the root, $0$ at the root, $x(\delta^{\mathrm{in}}(S))\ge1$), this characterizes the rational points of $\mathcal A_r$ by in-degree and rooted-cut constraints. Equivalently, $w$ is a sum of $k$ spanning $r$-arborescences counted fractionally. This is the polyhedral form of Edmonds' arborescence packing theorem, which Section 2 of the source uses to obtain a point of $\mathcal A_r$ from a minimum rooted cut value.
--
--   **Formalization Note** In-degrees are sums over all identifiers $e\in\mathrm{Fin}\,m$ with head $v$, including identifiers that are not arcs of $G$; cut weights count only arcs of $G$.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 2, arborescence polytope A_r and Edmonds' arborescence packing theorem [Edm73] used in the proof of Theorem 2.1, p. 2-3; converse of the valid constraints (arborescence_polytope_valid) at rational points; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem arborescence_polytope_rational_char {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℕ)
    (k : ℕ) (hk : 1 ≤ k)
    (hdeg : ∀ v, ∑ e ∈ Finset.univ.filter (fun e => G.head e = v), w e = if v = r then 0 else k)
    (hcut : ∀ S, IsRootedCut r S → k ≤ ∑ e ∈ G.enteringArcs S, w e) :
    (fun e => (w e : ℝ) / k) ∈ arborescencePolytope G r := by sorry

end DirectedGlobalMincut.Sampling

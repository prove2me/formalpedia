-- Prove2me | Theorems.hex_7a.hex_cc.Thm_DirectedGlobalMincut_Sampling_integral_cut_point_is_tree
-- name    : DirectedGlobalMincut.Sampling.integral_cut_point_is_tree
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:42:49.345831+00:00
-- url     : https://prove2.me/theorems/7acc74ae-73e6-5d81-a588-d806a8dcebdc
-- title:
--   Integral $f$ with $f(E)=n-1$ and $f(\delta^-(S))\ge1$ is an arborescence
-- statement:
--   An integral flow of total value $n-1$ that crosses every rooted cut is the indicator vector of a spanning arborescence.
--
--   Let $G=(V,E)$ be a digraph with $n$ vertices and root $r$; parallel arcs and loops are allowed. Let $f:E\to\mathbb Z_{\ge0}$ satisfy
--
--   1. $f(E)=n-1$, and
--   2. $f(\delta^-(S))\ge1$ for every nonempty $S\subseteq V$ with $r\notin S$.
--
--   Then there is a spanning $r$-arborescence $R$ of $G$ with $f=\mathbf 1_R$.
--
--   This is the integral form of the remark after Claim 4.1. If the flow $h$ of the support-mixing network crossed every rooted cut on its own, then (after rounding) it would itself be an arborescence, and the contraction step of Lemma 2.2 could output a tree with marginals at most $q$ rather than $(\mathbf 1_T+q)/2$. Figure 2 of the paper shows that $h$ need not have this property, which is why the original tree $T$ is mixed in.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 4.2, remark after Claim 4.1 (p. 6): 'If we were able to show that h(delta^-(S)) >= 1 for any non-empty root-excluding set S, we could use it to significantly strengthen Lemma 2.2'; integral points of {f(E) = n-1, f(delta^-(S)) >= 1} are arborescences; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem integral_cut_point_is_tree {n m : ℕ} (G : Graph n m) (r : Fin n) (f : Fin m → ℕ)
    (hf : ∑ e, f e = n - 1)
    (hc : ∀ S, IsRootedCut r S → 1 ≤ ∑ e ∈ G.enteringArcs S, f e) :
    ∃ R, IsTree G r R ∧ ∀ e, f e = if e ∈ R then 1 else 0 := by sorry

end DirectedGlobalMincut.Sampling

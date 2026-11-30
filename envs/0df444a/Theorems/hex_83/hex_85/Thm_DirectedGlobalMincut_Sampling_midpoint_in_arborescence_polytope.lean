-- Prove2me | Theorems.hex_83.hex_85.Thm_DirectedGlobalMincut_Sampling_midpoint_in_arborescence_polytope
-- name    : DirectedGlobalMincut.Sampling.midpoint_in_arborescence_polytope
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T01:49:34.223127+00:00
-- url     : https://prove2.me/theorems/83855db7-0800-5886-90ba-407ce96c9897
-- title:
--   $(\mathbf 1_T+h)/2$ lies in the arborescence polytope (Lemma 3.1 $\Rightarrow$ Lemma 2.2)
-- statement:
--   The midpoint of $T$ and a point satisfying Lemma 3.1 (b)–(c) is a fractional arborescence.
--
--   Let $G=(V,E)$ be a digraph with root $r$, let $T$ be a spanning $r$-arborescence, and let $h\in\mathbb R_{\ge0}^E$ satisfy
--   $$h(E)=n-1\qquad\text{and}\qquad(\mathbf 1_T+h)(\delta^-(S))\ge2\ \text{ for every rooted cut } S .$$
--   Then
--   $$\frac{\mathbf 1_T+h}{2}\in\mathcal A_r ,$$
--   where $\mathcal A_r$ is the $r$-arborescence polytope, the convex hull of incidence vectors of spanning $r$-arborescences.
--
--   This is the step from Lemma 3.1 to Lemma 2.2. Writing $(\mathbf 1_T+h)/2$ as a convex combination of arborescences and sampling $T'$ from it gives $\mathbb E[\mathbf 1_{T'}\mid T]=(\mathbf 1_T+h)/2\le(\mathbf 1_T+q)/2$ whenever $h\le q$.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Lemma 2.2 (p. 3: E[1_{T'} | T] <= (1_T + q)/2) together with Lemma 3.1 (b)-(c), p. 3: the point (1_T + h)/2 is a fractional arborescence, so T' can be sampled from an Edmonds decomposition of it; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem midpoint_in_arborescence_polytope {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (hT : IsTree G r T) (h : Fin m → ℝ) (h0 : ∀ e, 0 ≤ h e) (htot : ∑ e, h e = (n : ℝ) - 1)
    (hcut : ∀ S, IsRootedCut r S → 2 ≤ cutWeight G (fun e => incidence T e + h e) S) :
    (fun e => (incidence T e + h e) / 2) ∈ arborescencePolytope G r := by sorry

end DirectedGlobalMincut.Sampling

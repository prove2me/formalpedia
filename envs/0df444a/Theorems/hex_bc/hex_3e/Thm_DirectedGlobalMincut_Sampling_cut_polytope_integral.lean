-- Prove2me | Theorems.hex_bc.hex_3e.Thm_DirectedGlobalMincut_Sampling_cut_polytope_integral
-- name    : DirectedGlobalMincut.Sampling.cut_polytope_integral
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T06:09:01.746751+00:00
-- url     : https://prove2.me/theorems/bc3ec6aa-7b9a-52ca-9f54-2f62603d3997
-- title:
--   The Lemma 3.1 polytope $P_T$ is integral: extreme points are $0/1$
-- statement:
--   The polytope of fractional solutions of Lemma 3.1 is integral.
--
--   Let $G=(V,E)$ be a digraph with root $r$ and let $T$ be a spanning $r$-arborescence. Consider
--   $$P_T=\Bigl\{h\in\mathbb R^E:\ h\ge0,\quad h(E)=n-1,\quad(\mathbf 1_T+h)(\delta^-(S))\ge2\ \text{ for every nonempty } S\subseteq V\setminus\{r\}\Bigr\},$$
--   the set of fractional vectors satisfying Lemma 3.1 (b) and (c). Then:
--
--   1. $P_T$ is the convex hull of its $0/1$ points, $P_T=\operatorname{conv}\{\mathbf 1_R:\mathbf 1_R\in P_T\}$;
--   2. every extreme point of $P_T$ is the indicator vector $\mathbf 1_R$ of an edge set $R$.
--
--   By `swap_structure_iff_integral_point`, the $0/1$ points of $P_T$ are exactly the swap structures of $T$. This is the polyhedral reason that the fractional flow $h$ of Section 4 can be rounded (Theorem 4.4) to a random integral $f$ with $\mathbb E[f]=h$ that still satisfies Lemma 3.1 (b)–(c) pointwise.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Lemma 3.1 (b)-(c) (p. 3) and Section 4.4 (p. 10, flow rounding via Theorem 4.4): the polytope of fractional solutions of Lemma 3.1 (b)-(c) is integral, i.e. it is the convex hull of its integral points and all its extreme points are 0/1 vectors; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_2d.hex_01.Def_DirectedGlobalMincut_Sampling_Flows
open Classical

namespace DirectedGlobalMincut.Sampling

theorem cut_polytope_integral {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (hT : IsTree G r T) :
    let P : Set (Fin m → ℝ) := {h | (∀ e, 0 ≤ h e) ∧ ∑ e, h e = (n : ℝ) - 1 ∧
      ∀ S, IsRootedCut r S → 2 ≤ cutWeight G (fun e => incidence T e + h e) S}
    P = convexHull ℝ {x | x ∈ P ∧ ∃ R : Finset (Fin m), x = incidence R} ∧
      ∀ h ∈ P.extremePoints ℝ, ∃ R : Finset (Fin m), h = incidence R := by sorry

end DirectedGlobalMincut.Sampling

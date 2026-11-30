-- Prove2me | Theorems.hex_54.hex_63.Thm_DirectedGlobalMincut_Sampling_cut_polytope_caratheodory
-- name    : DirectedGlobalMincut.Sampling.cut_polytope_caratheodory
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T07:52:55.967535+00:00
-- url     : https://prove2.me/theorems/5463cfe2-2b59-5618-ad0b-4742dde45e3b
-- title:
--   A Lemma 3.1 solution is a convex combination of at most $m+1$ swap structures
-- statement:
--   Sparse integral decomposition of a fractional solution of Lemma 3.1.
--
--   Let $G=(V,E)$ be a digraph with $m$ arcs and root $r$, let $T$ be a spanning $r$-arborescence, and let $h\in\mathbb R_{\ge0}^E$ satisfy
--   $$h(E)=n-1\qquad\text{and}\qquad(\mathbf 1_T+h)(\delta^-(S))\ge2\ \text{ for every nonempty } S\subseteq V\setminus\{r\}.$$
--   Then there are $k\le m+1$ arc sets $R_1,\dots,R_k$ and weights $c_1,\dots,c_k>0$ with $\sum_ic_i=1$ such that
--
--   1. each $\mathbf 1_{R_i}$ satisfies the same conditions: $|R_i|=n-1$ and $(\mathbf 1_T+\mathbf 1_{R_i})(\delta^-(S))\ge2$ for every rooted cut $S$ (so $R_i$ is a swap structure of $T$);
--   2. $h=\sum_ic_i\mathbf 1_{R_i}$.
--
--   Hence the random integral flow $f$ of Lemma 3.1, with $\mathbb E[f]=h$, can be chosen with at most $m+1$ outcomes. Algorithm 1 then outputs one of at most $2(m+1)$ arborescences. The bound comes from Carathéodory's theorem applied to the integral polytope $P_T$ (`cut_polytope_integral`).
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Lemma 3.1 (pp. 3-4) and Algorithm 1 (p. 4): a fractional solution h of Lemma 3.1 (b)-(c) is a convex combination of at most m+1 integral solutions (swap structures), so the random integral flow f with E[f] = h can be taken with support of size at most m+1; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_2d.hex_01.Def_DirectedGlobalMincut_Sampling_Flows
open Classical

namespace DirectedGlobalMincut.Sampling

theorem cut_polytope_caratheodory {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (hT : IsTree G r T) (h : Fin m → ℝ) (h0 : ∀ e, 0 ≤ h e) (htot : ∑ e, h e = (n : ℝ) - 1)
    (hcut : ∀ S, IsRootedCut r S → 2 ≤ cutWeight G (fun e => incidence T e + h e) S) :
    ∃ (k : ℕ) (c : Fin k → ℝ) (R : Fin k → Finset (Fin m)), k ≤ m + 1 ∧ (∀ i, 0 < c i) ∧
      ∑ i, c i = 1 ∧
      (∀ i, (∀ e, 0 ≤ incidence (R i) e) ∧ ∑ e, incidence (R i) e = (n : ℝ) - 1 ∧
        ∀ S, IsRootedCut r S → 2 ≤ cutWeight G (fun e => incidence T e + incidence (R i) e) S) ∧
      ∀ e, h e = ∑ i, c i * incidence (R i) e := by sorry

end DirectedGlobalMincut.Sampling

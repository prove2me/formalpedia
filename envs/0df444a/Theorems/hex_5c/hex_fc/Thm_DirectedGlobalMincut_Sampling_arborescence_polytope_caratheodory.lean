-- Prove2me | Theorems.hex_5c.hex_fc.Thm_DirectedGlobalMincut_Sampling_arborescence_polytope_caratheodory
-- name    : DirectedGlobalMincut.Sampling.arborescence_polytope_caratheodory
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:30:24.803445+00:00
-- url     : https://prove2.me/theorems/5cfc497d-4af0-5a17-822f-682d03bd9657
-- title:
--   A point of $\mathcal A_r$ is a mixture of at most $m+1$ arborescences
-- statement:
--   Every point of the arborescence polytope is a convex combination of at most $m+1$ arborescences.
--
--   Let $G=(V,E)$ be a digraph with $m$ arcs and root $r$, and let $x\in\mathcal A_r=\operatorname{conv}\{\mathbf 1_T: T\text{ a spanning } r\text{-arborescence}\}$. Then there are $k\le m+1$ spanning $r$-arborescences $U_1,\dots,U_k$ and weights $c_1,\dots,c_k>0$ with $\sum_ic_i=1$ such that
--   $$x=\sum_{i=1}^kc_i\,\mathbf 1_{U_i}.$$
--
--   In the proof of Theorem 1.1, the point $x\in\mathcal A_r$ is the average of the $\lambda$ edge-disjoint arborescences from Edmonds' packing theorem, and $\lambda$ can be large. Carathéodory's theorem shows that the same point is a mixture of at most $m+1$ arborescences. So sampling an arborescence with inclusion probabilities exactly $x$ needs only a distribution with at most $m+1$ outcomes.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, definition of A_r (p. 2) and the proof of Theorem 1.1 (p. 3, 'Their average x in A_r'): every point of the arborescence polytope is a convex combination of at most m+1 spanning r-arborescences (Carathéodory); https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem arborescence_polytope_caratheodory {n m : ℕ} (G : Graph n m) (r : Fin n) (x : Fin m → ℝ)
    (hx : x ∈ arborescencePolytope G r) :
    ∃ (k : ℕ) (c : Fin k → ℝ) (U : Fin k → Finset (Fin m)), k ≤ m + 1 ∧ (∀ i, 0 < c i) ∧
      ∑ i, c i = 1 ∧ (∀ i, IsTree G r (U i)) ∧ ∀ e, x e = ∑ i, c i * incidence (U i) e := by sorry

end DirectedGlobalMincut.Sampling

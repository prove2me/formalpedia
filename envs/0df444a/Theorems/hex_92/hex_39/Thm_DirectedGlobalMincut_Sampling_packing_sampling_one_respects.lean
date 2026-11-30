-- Prove2me | Theorems.hex_92.hex_39.Thm_DirectedGlobalMincut_Sampling_packing_sampling_one_respects
-- name    : DirectedGlobalMincut.Sampling.packing_sampling_one_respects
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:46:46.5659+00:00
-- url     : https://prove2.me/theorems/9239035f-b5ed-5e87-91e3-8cf99273e0f0
-- title:
--   Sampling from an $\alpha$-approximate arborescence packing 1-respects the mincut w.p. $\ge 2-\alpha$
-- statement:
--   Sampling once from an approximate fractional arborescence packing.
--
--   Let $G$ be a directed graph with root $r$ and arc weights $w$. A fractional arborescence packing is a family of spanning $r$-arborescences $U_1,\dots,U_k$ with weights $y_i\ge0$ such that every arc $e$ is used with total weight at most its capacity:
--   $$\sum_i y_i\,\mathbf 1_{U_i}(e)\le w(e).$$
--   Let $Y=\sum_iy_i>0$ be its value, and let $S$ be a rooted cut with $w(\delta^{-}(S))\le\alpha Y$. Sample $U_i$ with probability $y_i/Y$. Then
--   $$\Pr[\,U_i\text{ 1-respects }S\,]\ \ge\ 2-\alpha .$$
--
--   If the packing is $\alpha$-approximate, i.e. $Y\ge\lambda/\alpha$, every rooted minimum cut satisfies the hypothesis. For $\alpha<2$, one sampled tree then $1$-respects a rooted minimum cut with probability at least $2-\alpha>0$. This is the "previous approach" of Section 2 of the source, which the paper replaces by iterative arborescence sampling because no fast $(1+\varepsilon)$-approximate packing algorithm is known.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 2, 'Previous approach: Sampling once from arborescence packing', p. 2: 'An alpha-approximate fractional arborescence packing where alpha < 2 suffices: sampling a tree from the packing gives expected crossings at most alpha, hence probability at least 2 - alpha of being 1-respecting'; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem packing_sampling_one_respects {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ)
    (k : ℕ) (y : Fin k → ℝ) (U : Fin k → Finset (Fin m)) (hy : ∀ i, 0 ≤ y i)
    (hU : ∀ i, IsTree G r (U i)) (hpack : ∀ e, ∑ i, y i * incidence (U i) e ≤ w e)
    (hY : 0 < ∑ i, y i) (α : ℝ) (S : Finset (Fin n)) (hS : IsRootedCut r S)
    (hα : ∑ e ∈ G.enteringArcs S, w e ≤ α * ∑ i, y i) :
    2 - α ≤ ∑ i, y i / (∑ j, y j) * (if OneRespects G (U i) S then 1 else 0) := by sorry

end DirectedGlobalMincut.Sampling

-- Prove2me | Theorems.hex_8e.hex_2b.Thm_DirectedGlobalMincut_Sampling_optimal_packing_one_respects
-- name    : DirectedGlobalMincut.Sampling.optimal_packing_one_respects
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:36:23.767462+00:00
-- url     : https://prove2.me/theorems/8e2b6ea0-da73-5ca9-ba88-dcc54f5abd41
-- title:
--   Optimal packing: every tree of positive weight $1$-respects every rooted min cut
-- statement:
--   In an optimal fractional arborescence packing, every tree of positive weight $1$-respects every rooted minimum cut.
--
--   Let $G=(V,E)$ be a digraph with root $r$ and arc weights $w$. Let $U_1,\dots,U_k$ be spanning $r$-arborescences with weights $y_i\ge0$ forming a fractional packing:
--   $$\sum_i y_i\,\mathbf 1_{U_i}(e)\le w(e)\quad\text{for every arc }e .$$
--   Let $S$ be a rooted cut ($S\ne\emptyset$, $r\notin S$) whose weight does not exceed the value of the packing:
--   $$w(\delta^-(S))\le\sum_i y_i .$$
--   Then every $U_i$ with $y_i>0$ $1$-respects $S$, that is, $|U_i\cap\delta^-(S)|=1$.
--
--   By Edmonds' theorem a packing of value $\lambda$ (the rooted connectivity) exists, and every rooted minimum cut $S$ has $w(\delta^-(S))=\lambda$. Hence each tree in the support of an optimal packing $1$-respects every rooted minimum cut. This is the exact case $\alpha=1$ of the packing approach discussed in Section 2. It explains why an exact, or $(1+\varepsilon)$-approximate, packing would suffice, and why the paper instead improves the marginals of a single random tree.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 2, 'Previous approach: Sampling once from arborescence packing' (p. 2): an alpha-approximate fractional packing gives expected crossings at most alpha; the exact case alpha = 1 (Edmonds [Edm73]) forces every tree of positive weight to 1-respect; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem optimal_packing_one_respects {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ)
    (k : ℕ) (y : Fin k → ℝ) (U : Fin k → Finset (Fin m)) (hy : ∀ i, 0 ≤ y i)
    (hU : ∀ i, IsTree G r (U i)) (hpack : ∀ e, ∑ i, y i * incidence (U i) e ≤ w e)
    (S : Finset (Fin n)) (hS : IsRootedCut r S)
    (hopt : ∑ e ∈ G.enteringArcs S, w e ≤ ∑ i, y i) :
    ∀ i, 0 < y i → OneRespects G (U i) S := by sorry

end DirectedGlobalMincut.Sampling

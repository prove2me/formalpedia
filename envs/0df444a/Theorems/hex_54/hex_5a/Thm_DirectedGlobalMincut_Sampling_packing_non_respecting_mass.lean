-- Prove2me | Theorems.hex_54.hex_5a.Thm_DirectedGlobalMincut_Sampling_packing_non_respecting_mass
-- name    : DirectedGlobalMincut.Sampling.packing_non_respecting_mass
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:44:27.511734+00:00
-- url     : https://prove2.me/theorems/545a2846-1c88-547e-9edf-8550a6023c9a
-- title:
--   Packing: non-$1$-respecting tree weight $\le w(\delta^-(S))-\sum_i y_i$
-- statement:
--   In a fractional arborescence packing, the weight of trees that do not $1$-respect a rooted cut is at most the cut's excess over the packing value.
--
--   Let $G=(V,E)$ be a digraph with root $r$ and arc weights $w$. Let $U_1,\dots,U_k$ be spanning $r$-arborescences with weights $y_i\ge0$ such that $\sum_iy_i\mathbf 1_{U_i}\le w$ arcwise, and let $Y=\sum_iy_i$ be the value of the packing. For every rooted cut $S$ ($S\ne\emptyset$, $r\notin S$):
--
--   1. $$\sum_iy_i\big(|U_i\cap\delta^-(S)|-1\big)\le w(\delta^-(S))-Y;$$
--   2. $$\sum_{i:\,U_i\text{ does not 1-respect }S}y_i\ \le\ w(\delta^-(S))-Y .$$
--
--   Dividing by $Y$ gives the statement of Section 2: sampling a tree proportionally to $y$ from a packing with $w(\delta^-(S))\le\alpha Y$ fails to $1$-respect $S$ with probability at most $\alpha-1$. The unnormalized form needs no assumption $Y>0$. When $w(\delta^-(S))\le Y$ it recovers `optimal_packing_one_respects`.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 2, 'Previous approach: Sampling once from arborescence packing' (p. 2): an alpha-approximate packing gives expected crossings at most alpha, hence probability at least 2 - alpha of being 1-respecting; unnormalized excess form; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem packing_non_respecting_mass {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ)
    (k : ℕ) (y : Fin k → ℝ) (U : Fin k → Finset (Fin m)) (hy : ∀ i, 0 ≤ y i)
    (hU : ∀ i, IsTree G r (U i)) (hpack : ∀ e, ∑ i, y i * incidence (U i) e ≤ w e)
    (S : Finset (Fin n)) (hS : IsRootedCut r S) :
    ∑ i, y i * (((U i ∩ G.enteringArcs S).card : ℝ) - 1) ≤ ∑ e ∈ G.enteringArcs S, w e - ∑ i, y i ∧
      ∑ i, y i * (if OneRespects G (U i) S then 0 else 1) ≤
        ∑ e ∈ G.enteringArcs S, w e - ∑ i, y i := by sorry

end DirectedGlobalMincut.Sampling

-- Prove2me | Theorems.hex_5a.hex_89.Thm_DirectedGlobalMincut_Sampling_edmonds_dominated_point
-- name    : DirectedGlobalMincut.Sampling.edmonds_dominated_point
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T05:30:30.535837+00:00
-- url     : https://prove2.me/theorems/5a8984e5-16a3-494d-b29d-40a7877701e8
-- title:
--   Normalized weights dominate a point of the arborescence polytope
-- statement:
--   Let $G=(V,E)$ be a finite directed multigraph with root $r$ and nonnegative integer arc weights $w_e$, and let $k\ge1$ be an integer such that every rooted cut $S$ (nonempty, $r\notin S$) has incoming weight $w(\delta^-(S))\ge k$. Then there is a point $x$ of the arborescence polytope
--
--   $$\mathcal A_r=\operatorname{conv}\{\mathbf 1_T : T \text{ a spanning out-arborescence of } G \text{ rooted at } r\}$$
--
--   such that
--
--   $$x_e\le \frac{w_e}{k}\qquad\text{for every arc } e .$$
--
--   In the paper's notation, with $\lambda$ the rooted min-cut value, $x$ is the average of $\lambda$ arc-disjoint arborescences of the weight multigraph. This is the step of the proof of Theorem 1.1 (p. 3) showing that $q(e)=w_e/L$ dominates a point of $\mathcal A_r$ whenever $0<L\le\lambda$. That is exactly the feasibility hypothesis needed by the marginal-contraction Lemma 2.2.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, proof of Theorem 1.1, p. 3 ("By Edmonds' packing theorem [Edm73], viewing weights as edge multiplicities gives λ edge-disjoint arborescences. Their average x ∈ A_r satisfies x_e ≤ w_e/λ"); also the proof of Lemma 2.2, p. 3; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts

namespace DirectedGlobalMincut.Sampling

theorem edmonds_dominated_point {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℕ) (k : ℕ)
    (hk : 1 ≤ k) (hcut : ∀ S, IsRootedCut r S → k ≤ ∑ e ∈ G.enteringArcs S, w e) :
    ∃ x ∈ arborescencePolytope G r, ∀ e, x e ≤ (w e : ℝ) / k := by sorry

end DirectedGlobalMincut.Sampling

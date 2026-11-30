-- Prove2me | Theorems.hex_c2.hex_83.Thm_DirectedGlobalMincut_Sampling_claim_4_2_all_trees_iff
-- name    : DirectedGlobalMincut.Sampling.claim_4_2_all_trees_iff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T05:09:34.540123+00:00
-- url     : https://prove2.me/theorems/c283aea5-db82-50c6-acb3-d66d620cba5f
-- title:
--   Claim 4.2 converse: $H_T$ feasible for every arborescence $T$ iff $q$ dominates $\mathcal A_r$
-- statement:
--   Claim 4.2 is an equivalence once feasibility is required at every arborescence.
--
--   Let $G=(V,E)$ be a digraph with root $r$ that has at least one spanning $r$-arborescence, and let $q\in\mathbb R_{\ge0}^E$ be a capacity vector. For a spanning $r$-arborescence $T$, let $H_T$ be the auxiliary flow network of Section 4. It has arc nodes $y_e$ with capacities $q(e)$, tree-arc sinks $t_f$ with unit demand, and an arc $y_e\to t_f$ whenever $f\in P_T(e)$. Then
--
--   $$q\ \text{dominates some point of } \mathcal A_r \iff H_T \text{ has a feasible flow routing } d \text{ for every spanning } r\text{-arborescence } T .$$
--
--   The direction $\Rightarrow$ is Claim 4.2. The converse fails for a single arborescence: there are $G$, $T$ and $q$ for which $H_T$ is feasible but $q$ dominates no point of $\mathcal A_r$ (`feasible_flow_without_domination`). So a single max-flow call cannot certify the hypothesis of Lemma 2.2, but feasibility at every $T$ is equivalent to it.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Claim 4.2 (Feasibility), p. 7: if q dominates some point of A_r then the network H_T has a feasible flow routing d; this is the converse when feasibility is required at every r-arborescence T (Section 4.1-4.3, pp. 5-7, with Algorithm 1, p. 4); https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_2d.hex_01.Def_DirectedGlobalMincut_Sampling_Flows

namespace DirectedGlobalMincut.Sampling

theorem claim_4_2_all_trees_iff {n m : ℕ} (G : Graph n m) (r : Fin n) (q : Fin m → ℝ)
    (hq : ∀ e, 0 ≤ q e) (hT : ∃ T, IsTree G r T) :
    Dominates G r q ↔ ∀ T, IsTree G r T → ∃ g, FeasibleFlow (warmNetwork G r T q) g := by sorry

end DirectedGlobalMincut.Sampling

-- Prove2me | Theorems.hex_7c.hex_95.Thm_KIIDEdgeMatch_lemma_3_14
-- name    : KIIDEdgeMatch.lemma_3_14
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:45:25.745832+00:00
-- url     : https://prove2.me/theorems/7c959ff0-a71e-5598-8398-24bdc5ce5563
-- title:
--   Lemma 3.14 — contribution of the free edges to LP*
-- statement:
--   **Lemma 3.14.** Let $M^*$ be a maximum matching and $x$ a feasible solution of the Natural LP (in particular an optimal one). At the end of any round $k$ of the unconstrained Greedy, the contribution of the free edges is at most
--   $$\sum_{e\in F(k)} x_e \le n\Big(1-\exp\Big(-\frac{2|F(k)\cap\hat E| + |F(k)\cap\bar E|}{2n}\Big)\Big) + \frac{(1-1/e)\,|F(k)\cap\bar E|}{2}.$$
--
--   Differences from the source:
--   - generalization: x the optimal solution of the Natural LP → any feasible x; reason: the proof uses only the constraints (2) and x_e ≤ 1 − 1/e; an optimal solution is feasible
--   - encoding: at the end of round k → for every finite arrival list K of unconstrained Greedy; reason: per-realization statement
-- source:
--   Yilong Feng, Haolong Li, Xiaowei Wu, Online Matching with KIID Edge Arrivals, arXiv:2606.16537v1, Lemma 3.14, p. 17 (PDF 18)

import Mathlib
import Definitions.hex_85.hex_83.Def_KIIDEdgeMatch_Analysis_Notation

namespace KIIDEdgeMatch

open Classical

/-- **Lemma 3.14** (arXiv:2606.16537v1, p. 17, PDF 18), for any feasible solution `x` of the Natural
LP (in particular an optimal one) and any maximum matching `M*`: at the end of any round `k` of
unconstrained Greedy, the contribution of the free edges is
`Σ_{e ∈ F(k)} x_e ≤ n·(1 − exp(−(2|F(k) ∩ Ê| + |F(k) ∩ Ē|)/(2n))) + (1 − 1/e)·|F(k) ∩ Ē|/2`. -/
theorem lemma_3_14 {V E : Type*} [Fintype V] [Fintype E] (G : TypeGraph V E) (M : Finset E)
    (hM : G.IsMaxMatching M) (x : E → ℝ) (hx : G.IsLPFeasible x) (K : List E) :
    ∑ e ∈ G.freeEdges K, x e ≤
      (G.nu : ℝ) * (1 - Real.exp (-((2 * ((G.freeEdges K ∩ G.Ehat M).card : ℝ) +
          ((G.freeEdges K ∩ G.Ebar M).card : ℝ)) / (2 * G.nu)))) +
        (1 - 1 / Real.exp 1) * ((G.freeEdges K ∩ G.Ebar M).card : ℝ) / 2 := by sorry

end KIIDEdgeMatch

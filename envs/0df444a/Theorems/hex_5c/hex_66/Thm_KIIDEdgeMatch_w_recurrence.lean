-- Prove2me | Theorems.hex_5c.hex_66.Thm_KIIDEdgeMatch_w_recurrence
-- name    : KIIDEdgeMatch.w_recurrence
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T05:32:44.114914+00:00
-- url     : https://prove2.me/theorems/5c66d19a-a789-5f69-bbf7-10ac5e027c05
-- title:
--   $\mathbb E[w(k+1)] - \mathbb E[w(k)] = \mathbb E[\Delta(k)]/m$
-- statement:
--   Let $G$ be a type-graph with $m$ edge types, $M^*\subseteq E$ a set of edge types (in the paper a maximum matching), and $\rho\in\mathbb R$. Run the unconstrained Greedy algorithm on $k$ KIID uniform arrivals. Let $w(k)=\hat g(k)+e^{\rho}\,\bar g(k)$ be the weight of its matching, where $\hat g$ counts matched edges in $\hat E\setminus M^*$ and $\bar g$ counts those in $\bar E\cup M^*$. Let $\Delta(k)=|\hat F(k)|+e^{\rho}|\bar F(k)|$ be the weight of the free edges, those with both endpoints still unmatched. Then for every $k\ge 0$
--
--   $$\mathbb E[w(k+1)] \;=\; \mathbb E[w(k)] + \frac{\mathbb E[\Delta(k)]}{m}.$$
--
--   This is Equation (4) of the paper. The $(k+1)$-th arrival is uniform over $E$, and Greedy accepts it exactly when it is free, which adds weight $1$ or $e^{\rho}$. The identity drives both the perfect-matching analysis (Section 3.2) and the general analysis (Section 3.3).
-- source:
--   Yilong Feng, Haolong Li, Xiaowei Wu, Online Matching with KIID Edge Arrivals, arXiv:2606.16537v1, §3.1, Equation (4), p. 12 (PDF 13)

import Mathlib
import Definitions.hex_85.hex_83.Def_KIIDEdgeMatch_Analysis_Notation

namespace KIIDEdgeMatch

open Classical

/-- Equation (4) (arXiv:2606.16537v1, p. 12, PDF 13): for the unconstrained Greedy on KIID arrivals,
`E[w(k+1)] − E[w(k)] = E[|F̂(k)| + e^ρ · |F̄(k)|] / m = E[Δ(k)] / m`. -/
theorem w_recurrence {V E : Type*} [Fintype V] [Fintype E] (G : TypeGraph V E) (M : Finset E)
    (ρ : ℝ) (k : ℕ) :
    G.expectList (k + 1) (G.w M ρ) = G.expectList k (G.w M ρ) + G.expectList k (G.Delta M ρ) / G.m := by sorry

end KIIDEdgeMatch

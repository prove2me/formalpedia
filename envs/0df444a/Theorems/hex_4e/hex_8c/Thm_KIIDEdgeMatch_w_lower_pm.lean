-- Prove2me | Theorems.hex_4e.hex_8c.Thm_KIIDEdgeMatch_w_lower_pm
-- name    : KIIDEdgeMatch.w_lower_pm
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T05:32:44.400154+00:00
-- url     : https://prove2.me/theorems/4e8cc7d8-c056-5d7e-9ab4-6c07de4becd3
-- title:
--   $\mathbb E[w(k)] \ge 0.1676\,n$ for $k\ge 0.05m$ (perfect-matching case, $\epsilon=0.01$, $\rho=0.95$)
-- statement:
--   Let $G$ be a type-graph with $m$ edge types that admits a perfect matching, let $n=\nu(G)$, and let $M^*$ be a maximum matching. Suppose the Natural LP satisfies $\mathrm{LP}^*\ge(1-\epsilon)\,n$ with $\epsilon=0.01$. Let $w(k)=\hat g(k)+e^{\rho}\bar g(k)$ be the weight of the unconstrained Greedy matching after $k$ KIID arrivals, with $\rho=0.95$. Then for every integer $k\ge 0.05\,m$
--
--   $$\mathbb E[w(k)] \;\ge\; 0.1676\, n.$$
--
--   This is the numerical bound behind Theorem 3.9. The paper derives it from Lemma 3.8, $\mathbb E[w(k)]\ge n f(k/m)$, where $f'=b(f)$, $f(0)=0$ and
--   $$b(z)=(1-z)\ln\frac{1-z}{\epsilon+z}+(e^{\rho}-1)(1-2z),$$
--   together with the computed value $f(0.05)\approx0.168$. The constant $0.1676$ is a certified lower bound slightly below that value. It suffices for Theorem 3.9, because $1-e^{-0.95}+e^{-1.9}\cdot0.1676>0.6383$.
-- source:
--   Yilong Feng, Haolong Li, Xiaowei Wu, Online Matching with KIID Edge Arrivals, arXiv:2606.16537v1, Lemma 3.8 and proof of Theorem 3.9, pp. 14-15 (PDF 15-16); proof of Lemma 3.8 p. 25 (PDF 26)

import Mathlib
import Definitions.hex_85.hex_83.Def_KIIDEdgeMatch_Analysis_Notation

namespace KIIDEdgeMatch

open Classical

/-- The quantitative content of Lemma 3.8 used in the proof of Theorem 3.9 (arXiv:2606.16537v1,
pp. 14–15, PDF 15–16), with `ϵ = 0.01`, `ρ = 0.95`: if the type-graph admits a perfect matching and
`LP* ≥ (1 − ϵ)·n`, then for every `k ≥ 0.05·m` the unconstrained Greedy weight satisfies
`E[w(k)] ≥ 0.1676·n` (the paper's numerical value is `f(0.05) ≈ 0.168`). -/
theorem w_lower_pm {V E : Type*} [Fintype V] [Fintype E] (G : TypeGraph V E)
    (hPM : G.HasPerfectMatching) (hLP : (1 - 0.01) * (G.nu : ℝ) ≤ G.LPstar) (M : Finset E)
    (hM : G.IsMaxMatching M) (k : ℕ) (hk : 0.05 * (G.m : ℝ) ≤ k) :
    0.1676 * (G.nu : ℝ) ≤ G.expectList k (G.w M 0.95) := by sorry

end KIIDEdgeMatch

-- Prove2me | Theorems.hex_d8.hex_bc.Thm_GMCPBandit_Regret_sparse_chernoff
-- name    : GMCPBandit.Regret.sparse_chernoff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T07:08:35.371197+00:00
-- url     : https://prove2.me/theorems/d8bc6632-213b-5787-b93e-37e1110cfe2b
-- title:
--   Chernoff bound for sparse centred sums: $\mathbb P(\sum_iY_i\ge t)\le e^{-t^2/(4mB^2)}$ when $|Y_i|\le B$, $\mathbb P(Y_i\ne0)\le p_i$, $\sum p_i\le m$
-- statement:
--   Let $(Y_i)_{i\in\iota}$ be independent real random variables on a probability space, and let $B>0$ with $|Y_i|\le B$ and $\mathbb E[Y_i]=0$ for every $i$. Suppose $\mathbb P(Y_i\ne0)\le p_i$, let $S\subseteq\iota$ be finite with $\sum_{i\in S}p_i\le m$, and let $0<t\le2mB$. Then
--   $$\mathbb P\Big(\sum_{i\in S}Y_i\ge t\Big)\le\exp\Big(-\frac{t^2}{4mB^2}\Big).$$
--
--   Hoeffding's inequality would give variance proxy $|S|B^2$. Here only the expected number $m$ of nonzero terms enters. This is the right form for the G-MCP-Bandit, where a time $s\le T$ contributes to the random-sample estimator of decision $k$ only with probability $\min\{1,t_0/s\}/|\mathcal K|$, so $m=O(C_0\log T)$ while $|S|=T$. It yields the gradient and sample-Hessian concentration steps (EC.63) and (EC.120)–(EC.123) of the paper for sums indexed by time, without conditioning on the random sample set.
--
--   **Formalization Note** The probability is `P.real`; independence is `iIndepFun`.
-- source:
--   Wang, Wei and Yao, Online Learning and Decision-Making under Generalized Linear Model with High-Dimensional Data, arXiv:1812.02962v1, pp. ec10 (EC.63) and ec19 (EC.120)–(EC.123): Hoeffding-type concentration of the gradient and Hessian entries over the random samples (here in a Bernstein-type form with the expected sample count m)

import Mathlib

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

/-- **Chernoff bound for sparse, bounded, centred independent sums** (the Hoeffding steps (EC.63),
(EC.120)–(EC.123) applied to the random samples, which are a sparse subset of the times). If
`Y_i` are independent, `|Y_i| ≤ B`, `𝔼Y_i = 0` and `ℙ(Y_i ≠ 0) ≤ p_i` with `∑_{i∈S} p_i ≤ m`, then for
`0 < t ≤ 2mB`, `ℙ(∑_{i∈S} Y_i ≥ t) ≤ exp(−t²/(4mB²))`. -/
theorem sparse_chernoff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {ι : Type*} (Y : ι → Ω → ℝ) (hind : iIndepFun Y P) (hmeas : ∀ i, Measurable (Y i))
    (B : ℝ) (hB : 0 < B) (hbd : ∀ i ω, |Y i ω| ≤ B) (hmean : ∀ i, ∫ ω, Y i ω ∂P = 0)
    (p : ι → ℝ) (hp : ∀ i, P.real {ω | Y i ω ≠ 0} ≤ p i) (S : Finset ι) (m : ℝ)
    (hm : ∑ i ∈ S, p i ≤ m) (t : ℝ) (ht : 0 < t) (htm : t ≤ 2 * m * B) :
    P.real {ω | t ≤ ∑ i ∈ S, Y i ω} ≤ Real.exp (-(t ^ 2 / (4 * m * B ^ 2))) := by sorry

end GMCPBandit.Regret

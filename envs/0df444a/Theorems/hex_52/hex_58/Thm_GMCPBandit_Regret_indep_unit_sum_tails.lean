-- Prove2me | Theorems.hex_52.hex_58.Thm_GMCPBandit_Regret_indep_unit_sum_tails
-- name    : GMCPBandit.Regret.indep_unit_sum_tails
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T08:59:27.119249+00:00
-- url     : https://prove2.me/theorems/5258222f-16ad-5972-9d2c-b11071294408
-- title:
--   Chernoff tails for sums of independent $[0,1]$-valued variables
-- statement:
--   Let $(Y_i)_{i\in\iota}$ be independent random variables on a probability space with values in $[0,1]$, and let $S$ be a finite set of indices. Then:
--
--   1. **Lower tail.** If $m\le\sum_{i\in S}\mathbb E Y_i$, then
--   $$\mathbb P\Big(\sum_{i\in S}Y_i\le\frac m2\Big)\le e^{-m/10}.$$
--   2. **Upper tail.** If $\sum_{i\in S}\mathbb E Y_i\le m$, then for every $a\in\mathbb R$
--   $$\mathbb P\Big(\sum_{i\in S}Y_i\ge a\Big)\le e^{\,2m-a}.$$
--
--   These are multiplicative Chernoff bounds with explicit constants. In the analysis of the G-MCP-Bandit they control counts of rounds. The lower tail applies to the random-sample size $|\mathcal R_k(T)|=\sum_s\mathbf 1\{\mathcal D_s=1,\ u_s=k\}$, whose mean is of order $C_0\log T$, and gives failure probability polynomially small in $T$ with an exponent proportional to $C_0$, as in Proposition 2. It also applies to the number of rounds with $x_s\in U_k$, as in Proposition 5. The upper tail bounds the number of exploration rounds $\sum_s\mathcal D_s$, whose mean is $O(t_0\log T)$, by a small fraction of $T$.
--
--   **Formalization Note** The proof uses the moment generating function of the sum (a product, by independence), the convexity bounds $e^{-y}\le1-\tfrac35y$ and $e^{y}\le1+2y$ on $[0,1]$, and Markov's inequality.
-- source:
--   Wang, Wei and Yao, Online Learning and Decision-Making under Generalized Linear Model with High-Dimensional Data, arXiv:1812.02962v1, p. 13, Proposition 2 and its proof (p. ec1, random sample size); p. 18, Proposition 5 and p. ec4, (EC.30) (count of rounds with x in U_k)

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

/-- **Chernoff bounds for independent `[0,1]`-valued variables** (the concentration of sample counts in
the proofs of Proposition 2 and Proposition 5, (EC.30)). For independent `Y_i ∈ [0, 1]` and a finite
index set `S`: if `m ≤ ∑ 𝔼Y_i` then `ℙ(∑ Y_i ≤ m/2) ≤ e^{−m/10}`; and if `∑ 𝔼Y_i ≤ m` then
`ℙ(∑ Y_i ≥ a) ≤ e^{2m − a}` for every `a`. -/
theorem indep_unit_sum_tails {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {ι : Type*} (Y : ι → Ω → ℝ) (hind : iIndepFun Y P)
    (hmeas : ∀ i, Measurable (Y i)) (h01 : ∀ i ω, 0 ≤ Y i ω ∧ Y i ω ≤ 1) (S : Finset ι) :
    (∀ m : ℝ, m ≤ ∑ i ∈ S, ∫ ω, Y i ω ∂P →
      P.real {ω | ∑ i ∈ S, Y i ω ≤ m / 2} ≤ Real.exp (-(m / 10))) ∧
    (∀ m a : ℝ, ∑ i ∈ S, ∫ ω, Y i ω ∂P ≤ m →
      P.real {ω | a ≤ ∑ i ∈ S, Y i ω} ≤ Real.exp (2 * m - a)) := by sorry

end GMCPBandit.Regret

-- Prove2me | Theorems.hex_8e.hex_4f.Thm_BoundedRandDistortion_claim_A_1_least_lambda
-- name    : BoundedRandDistortion.claim_A_1_least_lambda
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:11:50.292018+00:00
-- url     : https://prove2.me/theorems/8e4f0f53-1fda-52f5-8b17-9f0d52b35e27
-- title:
--   Claim A.1 — $\lambda(\theta,k,\varepsilon)$ is the least feasible $\lambda$
-- statement:
--   Let $\theta\in(\frac12,1)$, $\varepsilon\in(0,1)$ and let $k\ge7$ be an integer with $\frac1{k+1}+\varepsilon\le\frac2k$. Then $\lambda(\theta,k,\varepsilon)=\frac\theta{1-\theta}(\frac1{\theta(k+1)}+\frac\varepsilon\theta)^{1/k}$ is the minimum of the $\lambda$ satisfying $p\le\max\{\frac\lambda\theta(1-\theta),\frac\lambda\theta(1-(\frac1{k+1}+\varepsilon)p^{-k})\}$ for all $p\in[0,1]$.
--
--   Differences from the source:
--   - reading: θ and ε not restated in the claim → θ ∈ (1/2,1] and ε ∈ (0,1) from the RepApx Pruned Lotteries box (PDF 30), with θ = 1 handled below; reason: the claim is used for Lemma 6.3 in that range; its proof uses θ > 1/2 and θ ≤ 1
--   - encoding: θ ∈ (1/2, 1] → θ ∈ (1/2, 1); reason: at θ = 1 the formula θ/(1−θ) is undefined (+∞) and no finite λ is feasible; only this undefined case is excluded
--   - encoding: constraint for all p ∈ [0,1], with p^{−k} = +∞ at p = 0 → 0 ≤ λ and the constraint for all p ∈ (0,1]; reason: at p = 0 the constraint reads 0 ≤ (λ/θ)(1−θ), i.e. λ ≥ 0; same feasible set
--   - encoding: the minimum λ → IsLeast of the feasible set; reason: λ(θ,k,ε) is feasible and below every feasible λ
-- source:
--   arXiv:2602.08871v2, Claim A.1, p. 42 (PDF 44)

import Definitions.hex_89.hex_aa.Def_BoundedRandDistortion_lam

set_option autoImplicit false

open scoped Classical BigOperators

namespace BoundedRandDistortion

/-- Claim A.1 (PDF p. 44). For `θ ∈ (1/2, 1)`, `ε ∈ (0,1)` and an integer `k ≥ 7` with
`1/(k+1) + ε ≤ 2/k`, the minimum `λ` satisfying
`p ≤ max{(λ/θ)(1−θ), (λ/θ)(1 − (1/(k+1) + ε) p^{−k})}` for all `p ∈ [0,1]` is `λ(θ, k, ε)`. -/
theorem claim_A_1_least_lambda (θ ε : ℝ) (k : ℕ) (hθ0 : 1 / 2 < θ) (hθ1 : θ < 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hk : 7 ≤ k)
    (hc : 1 / ((k : ℝ) + 1) + ε ≤ 2 / (k : ℝ)) :
    IsLeast {l : ℝ | IsFeasibleLambda θ k ε l} (lam θ k ε) := by sorry

end BoundedRandDistortion

-- Prove2me | Theorems.hex_6b.hex_0b.Thm_AuctionsExperiments_lemma_A_5
-- name    : AuctionsExperiments.lemma_A_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:43:39.686943+00:00
-- url     : https://prove2.me/theorems/6b0bea63-a113-5752-958e-be8d9111dfec
-- title:
--   Lemma A.5 — for many bidders the kth-price auction has a unique equilibrium with MLRP bids
-- statement:
--   Fix $k\ge3$ and suppose: 1. $\Theta$ is finite; 2. the support of $F_\theta$ is $[\underline v,\overline v_\theta]$ with a common lower endpoint and $\overline v_{\theta'}>\overline v_\theta$ whenever $\theta'>\theta$; 3. each $F_\theta^{-1}$ is $k$ times continuously differentiable on $[0,1]$ with $\min_x(F_\theta^{-1})'(x)>0$; 4. for every pair $\theta'>\theta$, $\inf_{v\in I_\theta}\frac{d}{dv}\log\frac{f_{\theta'}(v)}{f_\theta(v)}>0$ (together with the Section 2 assumptions and the MLRP). Then there is $N>k$ such that for every $n\ge N$ the $k$-th-price auction with $n$ bidders has a unique symmetric monotone equilibrium (for any tie-breaking rule) and its bid distributions $(G^{kth}_\theta)$ satisfy the MLRP.
--
--   Differences from the source:
--   - encoding: support I_θ = [v̲, v̄_θ] (closed) → I_θ = [v̲, v̄_θ) with the density on (v̲, v̄_θ); reason: the endpoint is a null set
--   - encoding: inf_{v ∈ I_θ} d/dv log(f_θ′(v)/f_θ(v)) > 0 → ∃ η > 0 with η ≤ deriv (log (f_θ′/f_θ)) v for all v ∈ (v̲, v̄_θ); reason: a positive infimum is a positive lower bound; the open interior avoids the endpoint convention of the density version
--   - encoding: F_θ^{-1} k-times continuously differentiable with min_x (F_θ^{-1})′(x) > 0 → ContDiffOn ℝ k (quantile) [0, 1] and 0 < derivWithin (quantile) [0,1] x for every x ∈ [0, 1]; reason: a continuous positive derivative on a compact interval has a positive minimum
--   - encoding: “admits a unique equilibrium” → existence for every tie-breaking rule, and any two equilibria agree on every I_θ; reason: bidding functions are only defined on I_θ
--   - reading: ties broken by an arbitrary tie-breaking rule → a deterministic TieBreak (any strict ranking consistent with the bids), quantified universally and separately for each auction; reason: ties occur with probability zero in a symmetric monotone equilibrium (atomless bids), so the rule never matters; every rule is covered
--   - encoding: symmetric monotone equilibrium: continuous strictly increasing b_θ : I_θ → ℝ_+, best response at each θ → IsSymMonoEq: β θ continuous, strictly increasing, nonnegative on I_θ and, for every bidder i and type v ∈ I_θ, gain(x) + cost(β v) ≤ gain(β v) + cost(x) for all bids x ≥ 0 (ℝ≥0∞ lintegrals); reason: the inequality without subtraction is equivalent to v·P(win) − E[pay] maximal (taking x = 0 shows the equilibrium payment is finite)
--   - reading: density f_θ continuous and strictly positive on (v̲_θ, v̄_θ); MLRP pointwise → the density version is fixed to vanish off (v̲_θ, v̄_θ); the MLRP inequality is required for this version at all v > v′; reason: the MLRP is a pointwise condition on a version of the densities; this is the version the paper uses
-- source:
--   arXiv:2609.21168v1, Lemma A.5, p. 42

import Mathlib
import Definitions.hex_17.hex_70.Def_AuctionsExperiments_Model

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace AuctionsExperiments

/-- Lemma A.5 (arXiv:2609.21168v1, p. 42). Fix `k ≥ 3`. Suppose 1. `Θ` is finite; 2. the supports
`I_θ` have a common lower endpoint and upper endpoints strictly increasing in `θ`; 3. each
quantile function `F_θ⁻¹` is `k` times continuously differentiable on `[0, 1]` with
`min_x (F_θ⁻¹)'(x) > 0`; 4. for every pair `θ' > θ`, `inf_{v ∈ I_θ} d/dv log(f_θ'(v)/f_θ(v)) > 0`.
Then there is `N > k` such that for every `n ≥ N` the `k`-th-price auction with `n` bidders has a
unique symmetric monotone equilibrium (for any tie-breaking rule), and its bid distributions
`(G^kth_θ)` satisfy the MLRP. -/
theorem lemma_A_5 (k : ℕ) (hk : 3 ≤ k) (E : ValueFamily) (hE : E.MLRP) (hfin : E.Θ.Finite)
    (hlo : ∀ θ ∈ E.Θ, ∀ θ' ∈ E.Θ, E.vlo θ = E.vlo θ') (hhi : StrictMonoOn E.vhi E.Θ)
    (hq : ∀ θ ∈ E.Θ, ContDiffOn ℝ k (E.quantile θ) (Icc 0 1) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, 0 < derivWithin (E.quantile θ) (Icc 0 1) x)
    (hlr : ∀ θ ∈ E.Θ, ∀ θ' ∈ E.Θ, θ < θ' → ∃ η : ℝ, 0 < η ∧
      ∀ v ∈ Ioo (E.vlo θ) (E.vhi θ), η ≤ deriv (fun w => Real.log (E.f θ' w / E.f θ w)) v) :
    ∃ N : ℕ, k < N ∧ ∀ n : ℕ, N ≤ n → ∀ tb : TieBreak n,
      (∃ β : ℝ → ℝ → ℝ, IsSymMonoEq E n (kthPrice n k) tb β) ∧
      (∀ β β' : ℝ → ℝ → ℝ, IsSymMonoEq E n (kthPrice n k) tb β →
        IsSymMonoEq E n (kthPrice n k) tb β' → ∀ θ ∈ E.Θ, EqOn (β θ) (β' θ) (E.I θ)) ∧
      (∀ β : ℝ → ℝ → ℝ, IsSymMonoEq E n (kthPrice n k) tb β → FamilyMLRP E.Θ (bidLaw E β)) := by sorry

end AuctionsExperiments

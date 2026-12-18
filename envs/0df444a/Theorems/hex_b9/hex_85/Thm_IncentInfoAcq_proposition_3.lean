-- Prove2me | Theorems.hex_b9.hex_85.Thm_IncentInfoAcq_proposition_3
-- name    : IncentInfoAcq.proposition_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T22:02:28.963935+00:00
-- url     : https://prove2.me/theorems/b9855dae-5146-5b0b-87f6-b0358f84406c
-- title:
--   Proposition 3 — unobserved state, Gaussian signals: a cutoff in $|s_p-a|$ is optimal and $d^*$ with the effective precision $\Lambda$ is optimal (corrected: hypothesis for $d^*$)
-- statement:
--   Suppose the state is unobservable, the prior is uniform or Gaussian $N(0,1/\lambda_0^2)$, and the principal and the agent receive independent Gaussian signals $s_p \sim N(\theta, 1/\lambda_p^2)$ and $s \sim N(\theta, 1/\lambda^2)$; the transfer depends on $s_p - a$. For every (lower semicontinuous, well-posed) cost there exists an optimal transfer that is a cutoff transfer, and the cutoff transfer $d^* = \min\{d \ge \bar d \mid \Lambda(\lambda(d))d \ge \eta^{-1}(1)\}$ is optimal, where $\Lambda(\lambda) = (1/\lambda_p^2 + 1/\lambda^2)^{-1/2}$ for the uniform prior and $\Lambda(\lambda) = (1/\lambda_p^2 + 1/(\lambda^2 + \lambda_0^2))^{-1/2}$ for the Gaussian prior.
--
--   Differences from the source:
--   - encoding: the agent's posterior about s_p is N(s, 1/λ² + 1/λp²) (uniform) or N(sλ²/(λ0² + λ²), 1/(λ0² + λ²) + 1/λp²) (Gaussian) (pp. 56–57) → expected transfer E(Λ(λ); t) with the printed Λ and ϕ the standard normal density; truthful = zero displacement at Λ(λ(t)); reason: the paper's reduction: 'the agent's payoff maximization problem is same as in Section 4 except that sp replaces θ and his precision is Λ' (p. 56)
--   - encoding: Λ(λ) = (1/λp² + 1/λ²)^{−1/2} (uniform prior) → Λ(0) = 0; reason: the formula's limit at λ = 0 (no information), keeping E(0; t) = 0
--   - correction: the cutoff transfer d* = min{d ≥ d̄ | Λ(λ(d))d ≥ η⁻¹(1)} is optimal (no restriction on the cost) → adds a hypothesis for the d* part: under the uniform prior, some admissible transfer induces a positive precision; under the Gaussian prior, some cutoff satisfies IR (∃ d ≥ 0 with π(d) ≥ 0); then d̄ and d* exist and d* is optimal; reason: uniform prior (Λ(0) = 0): the proof sets this case aside ('If there is no t such that λ(t) > 0, then the problem is trivial', p. 45, footnote 26); there the set defining d* is empty or d̄ does not exist: c(0) = 0 and c = 10 on (0, ∞) (lower semicontinuous, well posed) give λ(d) = 0 for every d, so Λ(λ(d))d = 0 < η⁻¹(1); Gaussian prior (Λ(0) > 0): the claim fails only when no cutoff satisfies IR (e.g. c ≡ 2), where d̄ does not exist; if some cutoff participates and every λ(t) = 0, then d* = max(d̄, η⁻¹(1)/Λ(0)) is optimal
--   - encoding: d* = min{d ≥ d̄ | λ(d)d ≥ η⁻¹(1)}, d̄ = min{d ≥ 0 | π(d) ≥ 0} ('this minimum is well defined', p. 17; 'd* is well defined', p. 49) → IsDstar ϕ c d*: both minima exist (IsLeast) and the second is d*; π(d) ≥ 0 is Participates; reason: the paper asserts both minima are attained; stating attainment keeps sInf of an empty set out of the statement
--   - reading: 'every cost function', with λ(t) = max[argmax E(·; t) − c(·)] presupposed to exist (footnote 18, p. 12; p. 15) → costs with WellPosed ϕ c: for every admissible t, argmax_{λ ≥ 0} E(λ; t) − c(λ) has a largest element; reason: the paper's presupposition; read literally the result fails for c ≡ 0 and Gaussian ϕ (E(·; d) = 2Φ(λd) − 1 increases strictly to 1, so no transfer has an optimal precision and no transfer is optimal); it covers footnote 18's sufficient conditions and every test cost of the necessity proof (increasing, convex, C¹, tending to +∞)
--   - encoding: lower semicontinuous cost c(λ) of the precision λ ∈ [0, ∞) (p. 8) → c : ℝ → ℝ with LowerSemicontinuousOn c [0, ∞); reason: precisions are nonnegative; the values of c at negative arguments are never used
--   - encoding: transfers valued through a utility u, strictly increasing with u(0) = 0, u(1) = 1 (p. 9) → transfers paid in utils (u = id); reason: p. 10: equivalent and without loss of generality; the statement for a general u is this one after t ↦ u ∘ t
-- source:
--   F. Wu, Incentivizing Information Acquisition, arXiv:2410.13978v5, Proposition 3, §5.3, p. 25; proof pp. 56–57

import Mathlib
import Definitions.hex_18.hex_21.Def_IncentInfoAcq_EffectivePrecision

namespace IncentInfoAcq

/-- **Proposition 3** (arXiv:2410.13978v5, §5.3, p. 25; proof pp. 56–57). Suppose the state is
unobservable, the prior is uniform or Gaussian `N(0, 1/λ₀²)`, and the principal and the agent receive
independent Gaussian signals `s_p ∼ N(θ, 1/λ_p²)`, `s ∼ N(θ, 1/λ²)`. There exists an optimal transfer
that is a cutoff transfer (in `|s_p − a|`). Moreover, the cutoff transfer
`d* = min{d ≥ d̄ | Λ(λ(d)) d ≥ η⁻¹(1)}` is optimal, where
`Λ(λ) = (1/λ_p² + 1/λ²)^{−1/2}` for the uniform prior and
`Λ(λ) = (1/λ_p² + 1/(λ² + λ₀²))^{−1/2}` for the Gaussian prior.

**Formalization Note** The agent's expected transfer is `E(Λ(λ); t)` (the agent's posterior about
`s_p` is Gaussian with precision `Λ(λ)`, p. 56), with `Λ(0) = 0` for the uniform prior. The cost is
lower semicontinuous with a well-posed agent problem, as in Theorem 1. Under the uniform prior
(`Λ(0) = 0`) the `d*` part assumes, as in Theorem 2, that some admissible transfer induces a positive
precision. Under the Gaussian prior (`Λ(0) > 0`) it assumes, as in Proposition 2, only that some cutoff
satisfies IR. -/
theorem proposition_3 (lamp : ℝ) (hp : 0 < lamp) :
    (∀ c : ℝ → ℝ, LowerSemicontinuousOn c (Set.Ici 0) →
      WellPosedEff stdGaussian (LambdaUnobsUniform lamp) c →
      (∃ d, 0 ≤ d ∧ IsOptimalEff stdGaussian (LambdaUnobsUniform lamp) c (cutoff d)) ∧
        ((∃ t, IsAdmissible t ∧ 0 < inducedPrecisionEff stdGaussian (LambdaUnobsUniform lamp) c t) →
          ∃ dstar, IsDstarEff stdGaussian (LambdaUnobsUniform lamp) c dstar ∧
            IsOptimalEff stdGaussian (LambdaUnobsUniform lamp) c (cutoff dstar))) ∧
    (∀ lam0 : ℝ, 0 < lam0 → ∀ c : ℝ → ℝ, LowerSemicontinuousOn c (Set.Ici 0) →
      WellPosedEff stdGaussian (LambdaUnobsGauss lam0 lamp) c →
      (∃ d, 0 ≤ d ∧ IsOptimalEff stdGaussian (LambdaUnobsGauss lam0 lamp) c (cutoff d)) ∧
        ((∃ d, 0 ≤ d ∧ ParticipatesEff stdGaussian (LambdaUnobsGauss lam0 lamp) c (cutoff d)) →
          ∃ dstar, IsDstarEff stdGaussian (LambdaUnobsGauss lam0 lamp) c dstar ∧
            IsOptimalEff stdGaussian (LambdaUnobsGauss lam0 lamp) c (cutoff dstar))) := by sorry

end IncentInfoAcq

-- Prove2me | Theorems.hex_ae.hex_72.Thm_IncentInfoAcq_proposition_2
-- name    : IncentInfoAcq.proposition_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T22:02:18.524258+00:00
-- url     : https://prove2.me/theorems/ae7244e8-b6de-589f-988a-d0a9780c7caa
-- title:
--   Proposition 2 — Gaussian prior and signal: a cutoff is optimal and $d^*=\min\{d\ge\bar d\mid\Lambda(\lambda(d))d\ge\eta^{-1}(1)\}$ is optimal (corrected: some cutoff satisfies IR for $d^*$)
-- statement:
--   Suppose the prior $N(0, 1/\lambda_0^2)$ ($\lambda_0 > 0$) and the signal are Gaussian, so that the agent's posterior precision is $\Lambda(\lambda) = \sqrt{\lambda_0^2 + \lambda^2}$ and he is to report his posterior mean. For every (lower semicontinuous, well-posed) cost there exists an optimal transfer that is a cutoff transfer. Moreover, if some cutoff transfer satisfies IR, the cutoff transfer $d^* = \min\{d \ge \bar d \mid \Lambda(\lambda(d))d \ge \eta^{-1}(1)\}$ exists and is optimal.
--
--   Differences from the source:
--   - encoding: expected transfer E(Λ(λ); t) with posterior precision Λ(λ) and truthful report of the posterior mean (§5.2, p. 24) → E ϕ (Λ λ) t with ϕ the standard normal density; truthfulness is the zero report displacement at precision Λ(λ(t)); λ(t), π, d̄, optimality as in the baseline with this expected transfer; reason: the paper's reduction 'the expected transfer becomes E(Λ(λ); t)' (p. 24), Gaussian conjugacy
--   - correction: the cutoff transfer d* = min{d ≥ d̄ | Λ(λ(d))d ≥ η⁻¹(1)} is optimal (no restriction on the cost) → adds the hypothesis that some cutoff satisfies IR (∃ d ≥ 0 with π(d) ≥ 0); then d̄ and d* exist and d* is optimal; reason: when no cutoff satisfies IR (e.g. c ≡ 2 > 1 ≥ E), d̄ = min{d ≥ 0 | π(d) ≥ 0} does not exist, so the printed d* is undefined; this is the only failing case: because Λ(0) = λ0 > 0, if some cutoff participates and every transfer induces λ = 0, then d* = max(d̄, η⁻¹(1)/λ0) exists and is optimal, and if some λ(t) > 0 the first clause gives a participating cutoff (proof p. 45 and p. 56)
--   - encoding: d* = min{d ≥ d̄ | λ(d)d ≥ η⁻¹(1)}, d̄ = min{d ≥ 0 | π(d) ≥ 0} ('this minimum is well defined', p. 17; 'd* is well defined', p. 49) → IsDstar ϕ c d*: both minima exist (IsLeast) and the second is d*; π(d) ≥ 0 is Participates; reason: the paper asserts both minima are attained; stating attainment keeps sInf of an empty set out of the statement
--   - reading: 'every cost function', with λ(t) = max[argmax E(·; t) − c(·)] presupposed to exist (footnote 18, p. 12; p. 15) → costs with WellPosed ϕ c: for every admissible t, argmax_{λ ≥ 0} E(λ; t) − c(λ) has a largest element; reason: the paper's presupposition; read literally the result fails for c ≡ 0 and Gaussian ϕ (E(·; d) = 2Φ(λd) − 1 increases strictly to 1, so no transfer has an optimal precision and no transfer is optimal); it covers footnote 18's sufficient conditions and every test cost of the necessity proof (increasing, convex, C¹, tending to +∞)
--   - encoding: lower semicontinuous cost c(λ) of the precision λ ∈ [0, ∞) (p. 8) → c : ℝ → ℝ with LowerSemicontinuousOn c [0, ∞); reason: precisions are nonnegative; the values of c at negative arguments are never used
--   - encoding: transfers valued through a utility u, strictly increasing with u(0) = 0, u(1) = 1 (p. 9) → transfers paid in utils (u = id); reason: p. 10: equivalent and without loss of generality; the statement for a general u is this one after t ↦ u ∘ t
-- source:
--   F. Wu, Incentivizing Information Acquisition, arXiv:2410.13978v5, Proposition 2, §5.2, p. 24; proof p. 56

import Mathlib
import Definitions.hex_18.hex_21.Def_IncentInfoAcq_EffectivePrecision

namespace IncentInfoAcq

/-- **Proposition 2** (arXiv:2410.13978v5, §5.2, p. 24; proof p. 56). Suppose the prior
`N(0, 1/λ₀²)` and the signal are Gaussian, so that the expected transfer is `E(Λ(λ); t)` with
`Λ(λ) = √(λ₀² + λ²)` and the agent is to report his posterior mean. There exists an optimal transfer
that is a cutoff transfer. Moreover, the cutoff transfer `d* = min{d ≥ d̄ | Λ(λ(d)) d ≥ η⁻¹(1)}` is
optimal.

**Formalization Note** "For every cost function" (lower semicontinuous on `[0, ∞)`, well-posed agent
problem) as in Theorem 1. The `d*` part assumes that some cutoff satisfies IR (the set defining `d̄` is
nonempty). Without it the printed claim fails (`c ≡ 2`: no transfer participates and `d̄` does not
exist). Because `Λ(0) = λ₀ > 0`, this is the only failing case. Unlike Theorem 2, the case in which
every transfer induces precision `0` is not excluded: there `d* = max(d̄, η⁻¹(1)/λ₀)` is optimal. -/
theorem proposition_2 (lam0 : ℝ) (h0 : 0 < lam0) (c : ℝ → ℝ)
    (hc : LowerSemicontinuousOn c (Set.Ici 0)) (hwp : WellPosedEff stdGaussian (LambdaGauss lam0) c) :
    (∃ d, 0 ≤ d ∧ IsOptimalEff stdGaussian (LambdaGauss lam0) c (cutoff d)) ∧
      ((∃ d, 0 ≤ d ∧ ParticipatesEff stdGaussian (LambdaGauss lam0) c (cutoff d)) →
        ∃ dstar, IsDstarEff stdGaussian (LambdaGauss lam0) c dstar ∧
          IsOptimalEff stdGaussian (LambdaGauss lam0) c (cutoff dstar)) := by sorry

end IncentInfoAcq

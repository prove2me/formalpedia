-- Prove2me | Theorems.hex_c4.hex_1d.Thm_CalibMechDesign_proposition_1
-- name    : CalibMechDesign.proposition_1
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T19:52:54.339602+00:00
-- url     : https://prove2.me/theorems/c41d975a-c8e7-5097-a000-7db488b6fa6f
-- title:
--   Proposition 1 — calibrated outcomes are implementable by generalized two-stage mechanisms
-- statement:
--   With $N$ agents (types conditionally independent given the state, possibly correlated with it): if an outcome distribution $\vartheta\in\Delta(A\times\Theta\times\Omega)$ is implementable by an incentive compatible and individually rational calibrated mechanism, then it is implementable by an incentive compatible and individually rational generalized two-stage mechanism: there are a Bayes plausible $\beta:\Omega\to\Delta(\Delta(\Omega)^N)$, interim rules $\alpha_i:\Theta_i\times\Delta(\Omega)\to\Delta(A_i)$ and an ex-post rule $\alpha:\Theta\times\Omega\times\Delta(\Omega)^N\to\Delta(A)$ satisfying the consistency condition 3 of Definition 4, with $\vartheta(a,\theta,\omega)=\mu_0(\omega)f(\theta\mid\omega)\int\alpha(a\mid\theta,\omega,\mu)\beta(d\mu\mid\omega)$, and each $\alpha_i(\cdot\mid\cdot,\mu_i)$ IC and IR for agent $i$ holding $\mu_i$ on the support of $\mu_0\otimes\beta$.
--
--   Differences from the source:
--   - reading: β : Ω → Δ(Δ(Ω)^N) is Bayes plausible → every marginal β_i is Bayes plausible in the consistency form µ0(ω)β_i(D|ω) = ∫_D µ(ω) τ_{β_i}(dµ); reason: PDF 18 quotes Arieli et al.: β is Bayes plausible iff each marginal is; the consistency form is the one the proofs use (PDF 39–41)
--   - reading: IC(θ,s*) and IR(θ,s*) for every signal s* on the support of π_φ, conditioning on (θ,s*) → for almost every signal (every state of positive prior and Lebesgue-a.e. ε), conditioning through a measurable posterior map T (disintegration of µ0 ⊗ λ along the signal, as in Appendix B); reason: conditional expectations given a continuous signal are defined only almost everywhere; for a calibrated structure with finite support this is every signal in the support
--   - encoding: constraints stated with the posterior belief ∝ µ(ω) f(θ|ω) → constraints multiplied by the nonnegative normalizing constant; a type with probability zero given the signal or belief is unconstrained; reason: its posterior is undefined (Bayes' rule with a zero denominator); no other instance changes
--   - encoding: Δ(Ω), Δ(A), ε ~ U[0,1] → points of stdSimplex (finite sets) with the subspace Borel σ-algebra; ε ∈ unitInterval with Lebesgue measure volume; reason: Lean convention; same objects
-- source:
--   Doval and Smolin, Calibrated Mechanism Design, arXiv:2512.17858v2, Proposition 1, p. 18 (PDF 19)

import Mathlib
import Definitions.hex_38.hex_e0.Def_CalibMechDesign_MultiAgent

namespace CalibMechDesign

/-- **Proposition 1** (Doval and Smolin, Calibrated Mechanism Design, arXiv:2512.17858v2,
Proposition 1, p. 18 (PDF 19)). If an outcome distribution `ϑ ∈ Δ(A × Θ × Ω)` is implementable by
an incentive compatible and individually rational calibrated mechanism, then it is implementable
by an incentive compatible and individually rational generalized two-stage mechanism.

**Formalization Note.** `N` agents, types independent across agents conditional on the state
(Equation 1) and possibly correlated with it. Generalized two-stage mechanisms are Definition 4:
`β : Ω → Δ(Δ(Ω)^N)` with Bayes-plausible marginals (consistency form), interim rules
`α_i : Θ_i × Δ(Ω) → Δ(A_i)`, ex-post rule `α : Θ × Ω × Δ(Ω)^N → Δ(A)` with the consistency
condition 3 and `ϑ(a,θ,ω) = µ0(ω) f(θ|ω) ∫ α(a|θ,ω,µ) β(dµ|ω)`; IC and IR of every `α_i(·|·,µ_i)`
for agent `i` holding `µ_i` on the support of `µ0 ⊗ β`. -/
theorem proposition_1 {ι Ω : Type*} {Θ A : ι → Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω]
    [∀ i, Fintype (Θ i)] [∀ i, DecidableEq (Θ i)] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (M : MAModel ι Ω Θ A) (ϑ : (∀ i, A i) → (∀ i, Θ i) → Ω → ℝ) :
    CalibImplementableN M ϑ → GenTwoStageImplementable M ϑ := by sorry

end CalibMechDesign

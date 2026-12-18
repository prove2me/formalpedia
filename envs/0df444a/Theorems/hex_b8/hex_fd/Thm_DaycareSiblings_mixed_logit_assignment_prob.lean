-- Prove2me | Theorems.hex_b8.hex_fd.Thm_DaycareSiblings_mixed_logit_assignment_prob
-- name    : DaycareSiblings.mixed_logit_assignment_prob
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:48:16.344111+00:00
-- url     : https://prove2.me/theorems/b8fd53b7-4950-5689-90bc-d571800ca60c
-- title:
--   Equation (2) — mixed-logit probability of the observed assignment
-- statement:
--   Work under the law given the observed covariates $\tilde Z_f$. Let the tuples range over a finite set $T$, and assume:
--   - $\nu_f\sim N(0,I_2)$;
--   - the tuple shocks are i.i.d. standard Gumbel and independent of $\nu_f$;
--   - $\nu\mapsto V_\delta(\nu)$ is measurable;
--   - the random personalized choice set $\mathcal A_f$ is independent of $(\nu_f,(\varepsilon_{f,\delta})_\delta)$ (conditional independence).
--
--   Then for every finite set $A$ of tuples with $\Pr(\mathcal A_f=A)>0$ and every $\delta\in A$, the conditional probability given $\mathcal A_f=A$ that $\delta$ is the utility-maximizing tuple of $A$ is
--   $$\int_{\mathbb R^2}\frac{\exp V_\delta(\nu)}{\sum_{\delta'\in A}\exp V_{\delta'}(\nu)}\,\phi(\nu)\,d\nu.\tag{2}$$
--   By Goal 1, this is the probability $P_f(\mu(f);\vartheta)$ of the observed assignment $\mu(f)=\delta$.
--
--   Differences from the source:
--   - generalization: systematic utility V_{f,δ}(ν; ϑ) of equation (1) → any measurable V : ℝ² → T → ℝ; reason: the mixture identity uses only measurability of V; (1) is an instance
--   - reading: conditioning on (Z̃_f, e_f, 𝒜_f(e_f, μ)) and the assumption (e_f, 𝒜_f) ⊥⊥ (ν_f, {ε_{f,δ}}) | Z̃_f → P is the law given Z̃_f, and P is conditioned on the event 𝒜_f = A (positive probability), assuming 𝒜_f ⊥⊥ (ν_f, ε); reason: the choice probability depends on e_f only through 𝒜_f; conditioning on an event of positive probability avoids regular conditional probabilities
--   - reading: the probability of the observed assignment μ(f) → the probability that δ maximizes u_{f,·} over A; reason: by the discrete-choice implication of stability, μ(f) = δ exactly when δ is that maximizer
--   - encoding: the random set 𝒜_f → its membership indicator chooseSet : Ω → T → Bool, measurable for the product σ-algebra; reason: a finite set is determined by its indicator
-- source:
--   Kuno, Moriwaki, Takenami, Daycare Matching with Siblings: Social Implementation and Welfare Evaluation, arXiv:2604.13597v4, Mixed-logit assignment probability (Section 5.3, equation (2)), p. 18

import Mathlib
import Definitions.hex_6d.hex_2e.Def_DaycareSiblings_RandomUtility

/-!
# Mixed-logit assignment probability (Section 5.3, equation (2))

Kuno, Moriwaki and Takenami, arXiv:2604.13597v4, Mixed-logit assignment probability (Section 5.3,
equation (2)), p. 18 (PDF 19): "Integrating over the standard bivariate normal density `ϕ(ν)`, the
unconditional probability of the observed assignment is
`P_f(μ(f); ϑ) = ∫_{ℝ²} exp(V_{f,μ(f)}(ν; ϑ)) / Σ_{δ′ ∈ 𝒜_f(e_f,μ)} exp(V_{f,δ′}(ν; ϑ)) ϕ(ν) dν`."
together with the conditional-independence assumption on the same page:
`(e_f, 𝒜_f(e_f, μ)) ⊥⊥ (ν_f, {ε_{f,δ}}_δ) | Z̃_f`.
-/

open MeasureTheory ProbabilityTheory

namespace DaycareSiblings

/-- **Mixed-logit assignment probability, equation (2)** (Section 5.3, p. 18).

Work under the law `P` given the observed covariates `Z̃_f`. Let the tuples range over a finite type
`T`; let `ν_f ∼ N(0, I₂)`; let the tuple shocks `(ε_δ)` be i.i.d. standard Gumbel and independent of
`ν_f`; let `ν ↦ V_δ(ν)` be measurable. Let the random personalized choice set `𝒜_f` (encoded by its
membership indicator `T → Bool`) be independent of `(ν_f, (ε_δ)_δ)` (conditional independence). Then
for every finite set `A` of tuples with `P(𝒜_f = A) > 0` and every `δ ∈ A`, the probability, given
`𝒜_f = A`, that `δ` is the utility-maximizing tuple of `A` (the observed assignment `μ(f)` when
`μ(f) = δ`, by the discrete-choice implication of stability) is
`∫_{ℝ²} exp(V_δ(ν)) / Σ_{δ′ ∈ A} exp(V_{δ′}(ν)) ϕ(ν) dν`. -/
theorem mixed_logit_assignment_prob {Ω T : Type*} [MeasurableSpace Ω] [Fintype T] [DecidableEq T]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Ω → Fin 2 → ℝ) (hνmeas : Measurable ν) (hνlaw : P.map ν = stdNormal2)
    (ε : T → Ω → ℝ) (hε : IsIIDStdGumbel P ε)
    (hνε : IndepFun ν (fun ω t => ε t ω) P)
    (V : (Fin 2 → ℝ) → T → ℝ) (hV : ∀ t, Measurable (fun v => V v t))
    (chooseSet : Ω → T → Bool) (hset : Measurable chooseSet)
    (hCI : IndepFun chooseSet (fun ω => (ν ω, fun t => ε t ω)) P)
    (A : Finset T) (hA : P {ω | chooseSet ω = fun t => decide (t ∈ A)} ≠ 0)
    (δ : T) (hδ : δ ∈ A) :
    (P[|{ω | chooseSet ω = fun t => decide (t ∈ A)}])
        {ω | ∀ δ' ∈ A, δ' ≠ δ → V (ν ω) δ' + ε δ' ω < V (ν ω) δ + ε δ ω} =
      ENNReal.ofReal (∫ v, Real.exp (V v δ) / ∑ δ' ∈ A, Real.exp (V v δ') ∂stdNormal2) := by sorry

end DaycareSiblings

-- Prove2me | Theorems.hex_c1.hex_d8.Thm_CalibMechDesign_theorem_4
-- name    : CalibMechDesign.theorem_4
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:54:55.823413+00:00
-- url     : https://prove2.me/theorems/c1d8043c-0d2a-59be-8675-02763b503ba3
-- title:
--   Theorem 4 — dynamic mechanisms implement exactly the outcomes of two-stage mechanisms without profitable undetectable deviations and ex ante IR
-- statement:
--   Single agent, types i.i.d. $f$ independent of the state, limit-of-means preferences. A dynamic mechanism exists that implements $\vartheta\in\Delta(A\times\Theta\times\Omega)$ (the agent has a best response $(p,\sigma)$ under which the occupation measure on $A\times\Theta\times\Omega$ converges to $\vartheta$) if and only if $\vartheta$ can be implemented by an ex ante individually rational two-stage mechanism which lacks profitable undetectable deviations: $\vartheta(a,\theta,\omega)=\mu_0(\omega)f(\theta)\int_{\Delta(\Omega)}\alpha(a\mid\theta,\mu)\beta(d\mu\mid\omega)$ for all $(a,\theta,\omega)$, where $\beta$ is Bayes plausible and $\alpha(\cdot\mid\cdot,\mu)$ lacks profitable undetectable deviations and is ex ante individually rational at every $\mu$ in the support of $\mu_0\otimes\beta$.
--
--   Differences from the source:
--   - reading: β Bayes plausible: the distribution of posteriors has mean µ0 (footnote 19) → consistency form µ0(ω)β(D|ω) = ∫_D µ(ω) τ_β(dµ) for every ω and Borel D, τ_β = µ0 ⊗ β; reason: the text (PDF 14: µ is the designer's belief conditional on observing µ) and the proofs (PDF 41, 48) use the consistency of the labels, which implies the mean condition; under the mean-only reading the two-stage-to-calibrated direction fails (two states, β(·|ω1) = δ_µa, β(·|ω2) = δ_µb with mean µ0 and µa ≠ δ_ω1: the agent learns the state, not µa)
--   - reading: a dynamic mechanism implements ϑ → the mechanism has a best response (p,σ) (D.8) and the occupation measure on A × Θ × Ω (true types, realized allocations, a∅ after non-participation) converges to ϑ; reason: Section 5.2 and (C.24); truthtelling is not built into implementation (Theorem D.1 provides it)
--   - encoding: weak* limits; P by Ionescu-Tulcea → pointwise limits of finite vectors; finite-horizon laws P^T; reason: on finite sets weak* convergence is pointwise; occupation measures depend only on P^T
--   - encoding: Δ(Ω), Δ(A), ε ~ U[0,1] → points of stdSimplex (finite sets) with the subspace Borel σ-algebra; ε ∈ unitInterval with Lebesgue measure volume; reason: Lean convention; same objects
-- source:
--   Doval and Smolin, Calibrated Mechanism Design, arXiv:2512.17858v2, Theorem 4, p. 32 (PDF 33)

import Mathlib
import Definitions.hex_13.hex_a5.Def_CalibMechDesign_Dynamic

namespace CalibMechDesign

/-- **Theorem 4** (Implementable Outcomes via Dynamic Mechanisms; Doval and Smolin, Calibrated
Mechanism Design, arXiv:2512.17858v2, Theorem 4, p. 32 (PDF 33)). A dynamic mechanism exists that
implements outcome `ϑ ∈ Δ(A × Θ × Ω)` if and only if `ϑ` can be implemented by an ex ante
individually rational two-stage mechanism which lacks profitable undetectable deviations, that is,
`ϑ(a,θ,ω) = µ0(ω) f(θ) ∫_{Δ(Ω)} α(a|θ,µ) β(dµ|ω)` (Equation 16) where `β` is Bayes plausible and
`α(·|·,µ)` lacks profitable undetectable deviations and is ex ante IR on the support of `µ0 ⊗ β`.

**Formalization Note.** A dynamic mechanism is direct (`ϕ_t : Ω × (ΘA∅)^{t−1} × Θ → Δ(A)`,
Section 5.2); implementation requires a best response `(p,σ)` (D.8), not truthtelling, and
convergence of the occupation measure on `A × Θ × Ω` (true types, realized allocations, `a∅`
after non-participation) to `ϑ`. Definitions 7–8 are taken at belief `µ`, with payoff
`Σ_ω µ(ω) u(a,θ,ω)`. Both directions. -/
theorem theorem_4 {Ω Θ A : Type*} [Fintype Ω] [Fintype Θ] [Fintype A] [DecidableEq A]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (μ0 : Ω → ℝ) (hμ0 : μ0 ∈ stdSimplex ℝ Ω) (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ)
    (u : A → Θ → Ω → ℝ) (a0 : A) (ϑ : A → Θ → Ω → ℝ) :
    (∃ ϕ : DynMech Ω Θ A, DynImplements (priorMeasure μ0) f u a0 ϕ ϑ) ↔
      TwoStageImplementableWith μ0 (fun _ => f)
        (fun μ r => LacksPUD f (payoffAt u (μ : Ω → ℝ)) r ∧
          ExAnteIR f (payoffAt u (μ : Ω → ℝ)) a0 r) ϑ := by sorry

end CalibMechDesign

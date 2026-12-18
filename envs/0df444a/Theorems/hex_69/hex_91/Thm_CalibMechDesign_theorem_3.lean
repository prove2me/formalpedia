-- Prove2me | Theorems.hex_69.hex_91.Thm_CalibMechDesign_theorem_3
-- name    : CalibMechDesign.theorem_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:54:37.457184+00:00
-- url     : https://prove2.me/theorems/69913665-9f98-559c-96ba-df573be8dc0f
-- title:
--   Theorem 3 — repeated mechanisms implement exactly the IC/IR two-stage outcomes
-- statement:
--   Single agent with types redrawn i.i.d. from $f$ each period, independent of the state, and limit-of-means preferences. An outcome distribution $\vartheta\in\Delta(A\times\Theta\times\Omega)$ is implementable by a repeated mechanism (Definition 5: some repeated mechanism with finite message set $M\ni m_\varnothing$ and finite device set $E$ with law $\eta$ has a best response whose occupation measures converge to $\nu_\sigma$, and $\vartheta(a,\theta,\omega)=\sum_{\varepsilon,m}\nu_\sigma(a,\theta,m,\omega,\varepsilon)$) if and only if it can be implemented by an incentive compatible and individually rational two-stage mechanism: $\vartheta(a,\theta,\omega)=\mu_0(\omega)f(\theta)\int_{\Delta(\Omega)}\alpha(a\mid\theta,\mu)\beta(d\mu\mid\omega)$ for all $(a,\theta,\omega)$, where $\beta$ is Bayes plausible and $\alpha(\cdot\mid\cdot,\mu)$ is IC and IR for the agent holding belief $\mu$, for every $\mu$ in the support of $\mu_0\otimes\beta$.
--
--   Differences from the source:
--   - reading: β Bayes plausible: the distribution of posteriors has mean µ0 (footnote 19) → consistency form µ0(ω)β(D|ω) = ∫_D µ(ω) τ_β(dµ) for every ω and Borel D, τ_β = µ0 ⊗ β; reason: the text (PDF 14: µ is the designer's belief conditional on observing µ) and the proofs (PDF 41, 48) use the consistency of the labels, which implies the mean condition; under the mean-only reading the two-stage-to-calibrated direction fails (two states, β(·|ω1) = δ_µa, β(·|ω2) = δ_µb with mean µ0 and µa ≠ δ_ω1: the agent learns the state, not µa)
--   - encoding: finite sets M, E; weak* limits of occupation measures; P_σ by Ionescu-Tulcea → M = Fin nM, E = Fin nE; pointwise limits of the finite vectors ν^T; finite-horizon laws P^T; reason: every finite set is equivalent to some Fin n; on finite sets weak* convergence is pointwise; ν^T and E[U_T] depend only on P^T
--   - encoding: Δ(Ω), Δ(A), ε ~ U[0,1] → points of stdSimplex (finite sets) with the subspace Borel σ-algebra; ε ∈ unitInterval with Lebesgue measure volume; reason: Lean convention; same objects
-- source:
--   Doval and Smolin, Calibrated Mechanism Design, arXiv:2512.17858v2, Theorem 3, p. 28 (PDF 29)

import Mathlib
import Definitions.hex_13.hex_a5.Def_CalibMechDesign_Dynamic

namespace CalibMechDesign

/-- **Theorem 3** (Microfoundation of Calibrated Mechanism Design; Doval and Smolin, Calibrated
Mechanism Design, arXiv:2512.17858v2, Theorem 3, p. 28 (PDF 29)). An outcome distribution
`ϑ ∈ Δ(A × Θ × Ω)` is implementable by a repeated mechanism if and only if it can be implemented by
an incentive compatible and individually rational two-stage mechanism, that is,
`ϑ(a,θ,ω) = µ0(ω) f(θ) ∫_{Δ(Ω)} α(a|θ,µ) β(dµ|ω)` (Equation 15) where `β` is Bayes plausible and
`α(·|·,µ)` is IC and IR on the support of `µ0 ⊗ β`.

**Formalization Note.** Implementation by a repeated mechanism is Definition 5: some repeated
mechanism with finite message set `M ∋ m∅` and finite device set `E` with law `η` has a best
response `σ` (Equation 13, among behavioral strategies) whose occupation measures converge, and
`ϑ(a,θ,ω) = Σ_{ε,m} ν_σ(a,θ,m,ω,ε)`. Types are i.i.d. `f`, independent of the state, so the agent
told `µ` holds `µ`; IC and IR are for every type. `β` is an arbitrary experiment (consistency form
of Bayes plausibility). Both directions. -/
theorem theorem_3 {Ω Θ A : Type*} [Fintype Ω] [Fintype Θ] [Fintype A] [DecidableEq A]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (μ0 : Ω → ℝ) (hμ0 : μ0 ∈ stdSimplex ℝ Ω) (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ)
    (u : A → Θ → Ω → ℝ) (a0 : A) (ϑ : A → Θ → Ω → ℝ) :
    RepImplementable μ0 f u a0 ϑ ↔
      TwoStageImplementableWith μ0 (fun _ => f)
        (fun μ r => ICBelief u (μ : Ω → ℝ) r ∧ IRBelief u a0 (μ : Ω → ℝ) r) ϑ := by sorry

end CalibMechDesign

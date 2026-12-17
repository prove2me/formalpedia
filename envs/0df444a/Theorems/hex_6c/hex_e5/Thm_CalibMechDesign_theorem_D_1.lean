-- Prove2me | Theorems.hex_6c.hex_e5.Thm_CalibMechDesign_theorem_D_1
-- name    : CalibMechDesign.theorem_D_1
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T19:54:55.467037+00:00
-- url     : https://prove2.me/theorems/6ce5ba64-2480-51bf-8eeb-8512ac07a872
-- title:
--   Theorem D.1 — revelation principle for dynamic mechanisms under limit-of-means preferences
-- statement:
--   Let $\varphi=(\varphi_t)_t$ be a dynamic mechanism with a general (standard Borel) message space $M$, $\varphi_t:\Omega\times(MA_\varnothing)^{t-1}\times M\to\Delta(A)$, and suppose that $(p,\sigma)$ is a best response to $\varphi$ (D.8). Then a direct and full participation mechanism $\tilde\varphi$ (messages are type reports, and $a_\varnothing$ is implemented after any non-participation) exists such that (1) participation with probability 1 and truthtelling are a best response for the agent, and (2) the distribution over $\Omega\times(\Theta\times A)^\infty$ induced by $(\varphi,(p,\sigma))$ is the same as that induced by $\tilde\varphi$ under participation and truthtelling.
--
--   Differences from the source:
--   - encoding: equality of the distributions over Ω × (Θ × A)^∞ → equality, for every horizon T, of the laws of (ω, (θ_t, a_t)_{t<T}); reason: these are the finite-dimensional distributions; two probability measures on Ω × (Θ × A)^ℕ with the same finite-dimensional distributions are equal (Ionescu-Tulcea/Kolmogorov uniqueness)
--   - encoding: message space M (Polish), mechanisms and strategies as transition probabilities → M a standard Borel space; ϕ_t and σ_t Markov kernels, p_t measurable with values in [0,1]; reason: the appendix's convention that all sets are Polish with their Borel σ-algebra (PDF 38)
-- source:
--   Doval and Smolin, Calibrated Mechanism Design, arXiv:2512.17858v2, Theorem D.1, p. 69 (PDF 70)

import Mathlib
import Definitions.hex_13.hex_a5.Def_CalibMechDesign_Dynamic

namespace CalibMechDesign

/-- **Theorem D.1** (Doval and Smolin, Calibrated Mechanism Design, arXiv:2512.17858v2,
Theorem D.1, p. 69 (PDF 70)). Suppose that `(p,σ)` is a best response to the mechanism `ϕ`. Then a
direct and full participation mechanism `ϕ̃` exists such that
1. participation with probability 1 and truthtelling are a best response for the agent, and
2. the distribution over `Ω × (Θ × A)^∞` induced by `(ϕ,(p,σ))` is the same as that induced by
   `ϕ̃` under participation and truthtelling.

**Formalization Note.** The message space `M` is general (standard Borel, the appendix's Polish
convention), and the mechanism `ϕ_t : Ω × (M A∅)^{t−1} × M → Δ(A)` and the strategy are measurable
(Markov kernels). Best response is (D.8) among all behavioral strategies. A direct and full
participation mechanism has `M = Θ` and implements `a∅` after any non-participation. Conclusion 2
is stated as equality of the laws of `(ω, (θ_t, a_t)_{t<T})` for every horizon `T`: these are the
finite-dimensional distributions, which determine the law on `Ω × (Θ × A)^ℕ` (Ionescu-Tulcea /
Kolmogorov uniqueness). -/
theorem theorem_D_1 {Ω Θ A M : Type*} [Fintype Ω] [Fintype Θ] [Fintype A] [DecidableEq A]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] [MeasurableSpace M] [StandardBorelSpace M]
    (μ0 : Ω → ℝ) (hμ0 : μ0 ∈ stdSimplex ℝ Ω) (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ)
    (u : A → Θ → Ω → ℝ) (a0 : A) (ϕ : DynMech Ω M A) (hϕ : ϕ.IsMarkov)
    (st : AgentStrategy Θ M A) (hbr : IsBestResponse (priorMeasure μ0) f a0 u ϕ st) :
    ∃ ϕt : DynMech Ω Θ A, ϕt.IsMarkov ∧ IsFullParticipation a0 ϕt ∧
      IsBestResponse (priorMeasure μ0) f a0 u ϕt truthful ∧
      ∀ T, (playLaw (priorMeasure μ0) f a0 ϕ st T).map outcomePath =
        (playLaw (priorMeasure μ0) f a0 ϕt truthful T).map outcomePath := by sorry

end CalibMechDesign

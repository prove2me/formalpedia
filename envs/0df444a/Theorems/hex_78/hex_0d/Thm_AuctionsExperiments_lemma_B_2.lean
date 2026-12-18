-- Prove2me | Theorems.hex_78.hex_0d.Thm_AuctionsExperiments_lemma_B_2
-- name    : AuctionsExperiments.lemma_B_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:43:52.082425+00:00
-- url     : https://prove2.me/theorems/780dee3a-d5d6-585a-8ce1-2b60a4653bb5
-- title:
--   Lemma B.2 — ↑ϕ_θ(E) ⊇ ↑ϕ_θ′(E′) for upper sets E ⊇ E′ and θ < θ′
-- statement:
--   For a monotone family $(\phi_\theta)$, any upper sets $E\supseteq E'$ in $X_2$ and states $\theta<\theta'$ in $\Theta$: $\uparrow\phi_\theta(E)\supseteq\uparrow\phi_{\theta'}(E')$.
--
--   Differences from the source:
--   - generalization: stated within Theorem B.1’s setting → only the monotone family is assumed; reason: the proof uses only monotonicity in θ; the source statement is the special case
-- source:
--   arXiv:2609.21168v1, Online Appendix, Lemma B.2, p. 4 (PDF 49)

import Mathlib
import Definitions.hex_69.hex_dc.Def_AuctionsExperiments_Lehmann

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace AuctionsExperiments

/-- Lemma B.2 (arXiv:2609.21168v1, Online Appendix p. 4 = PDF 49). For a monotone family
`(ϕ_θ)`, any upper sets `E ⊇ E'` in `X₂` and states `θ < θ'` in `Θ`: `↑ϕ_θ(E) ⊇ ↑ϕ_θ'(E')`. -/
theorem lemma_B_2 {X₁ X₂ : Type*} [Lattice X₁] [Lattice X₂] [MeasurableSpace X₁]
    [MeasurableSpace X₂] (Θ : Set ℝ) (H₂ : ℝ → Measure X₂) (φ : ℝ → X₂ → X₁)
    (hφ : IsMonotoneFamily Θ H₂ φ) (E E' : Set X₂) (hE : IsUpperSet E) (hE' : IsUpperSet E')
    (hsub : E' ⊆ E) (θ θ' : ℝ) (hθ : θ ∈ Θ) (hθ' : θ' ∈ Θ) (hlt : θ < θ') :
    (upperClosure (φ θ' '' E') : Set X₁) ⊆ upperClosure (φ θ '' E) := by sorry

end AuctionsExperiments

-- Prove2me | Theorems.hex_aa.hex_d1.Thm_Noba2021_Bridges_residualDriftFromPathDerivative
-- name    : Noba2021.Bridges.residualDriftFromPathDerivative
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T19:33:12.351307+00:00
-- url     : https://prove2.me/theorems/aad159f7-8f9f-58cb-981e-2efd79224204
-- title:
--   A deterministic path derivative determines the small-time Lévy drift
-- statement:
--   Fubini at positive times and stationary increment laws identify the path slope with the Dirac weak limit at zero.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.residualDriftFromPathDerivative {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ × Ω → ℝ) (hm : Measurable X) (d b : ℝ)
    (hD : ∀ᵐ ω ∂P, ∀ᵐ s ∂(volume : Measure ℝ).restrict (Ioo 0 1),
      HasDerivAt (fun t => X (t,ω)) d s)
    (t : ℕ → ℝ) (ht : ∀ n, 0<t n) (hT : Tendsto t atTop (𝓝 0))
    (hLaw : ∀ s∈Ioo (0:ℝ) 1, ∀ n,
      P.map (fun ω => (X (s+t n,ω)-X (s,ω))/t n)
        =P.map (fun ω => X (t n,ω)/t n))
    (μ : ℕ → ProbabilityMeasure ℝ)
    (hμ : ∀ n, (μ n : Measure ℝ)=P.map (fun ω => X (t n,ω)/t n))
    (ζ : ProbabilityMeasure ℝ) (hζ : (ζ:Measure ℝ)=Measure.dirac b)
    (hLim : Tendsto μ atTop (𝓝 ζ)) :
    d=b := by sorry

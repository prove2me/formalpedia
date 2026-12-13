-- Prove2me | Theorems.hex_7c.hex_c2.Thm_RefractedLevy2010_Bridges_creepingKernelCancellation
-- name    : RefractedLevy2010.Bridges.creepingKernelCancellation
-- status  : Open
-- author  : @WillR
-- created : 2026-12-13T13:53:00.400049+00:00
-- url     : https://prove2.me/theorems/7cc219d0-3c69-55d0-b8ca-1f97d02f699e
-- title:
--   Exact analytic cancellation of the strict ruin-jump payoff
-- statement:
--   For the exact pair of scale functions, subtract the strict negative landing intensity integrated against the lower-killed density from the discounted ruin transform. Identify the remaining scalar as the Gaussian creeping term, with the immediate-ruin start treated separately.
-- source:
--   Kyprianou and Loeffen (2010), Refracted Lévy processes, Theorem 7.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section
set_option autoImplicit false

theorem RefractedLevy2010.Bridges.creepingKernelCancellation
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ b x q : ℝ) (hδ : Standing X δ) (hq : 0 < q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ => X.ψ θ - δ*θ) q V)
    (r : ℝ) (hr : IsRoot (fun θ => X.ψ θ - δ*θ) q r)
    (hx : 0 ≤ x) (hb : 0 ≤ b) :
    z W V q δ b x - q * tailLaplace W r b / tailLaplace (deriv W) r b * w W V δ b x 0 -
      (∫⁻ y, ENNReal.ofReal (downDensity W V δ b r x y)*X.ν (Iio 0 ∩ {z | y+z < 0})).toReal =
      if x = 0 ∧ ¬ X.BoundedVariation then 1
      else if X.σ = 0 then 0
      else X.σ^2/2 * (rightDeriv W x +
        δ * (∫ z in b..x, V (x-z)*iteratedDeriv 2 W z) -
        tailLaplace (iteratedDeriv 2 W) r b / tailLaplace (deriv W) r b *
          w W V δ b x 0) := by sorry

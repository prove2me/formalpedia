-- Prove2me | Theorems.hex_79.hex_9d.Thm_Renaud2019_Parisian_Bridges_profileRegularity
-- name    : Renaud2019.Parisian.Bridges.profileRegularity
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T02:22:43.635911+00:00
-- url     : https://prove2.me/theorems/799d9e94-1a20-5c89-8640-d1ca2a9a8344
-- title:
--   Analytic regularity of the actual barrier profile
-- statement:
--   Match the scale branch to the affine line at the barrier and the negative exponential at zero, using the Gaussian right-origin derivatives.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_51.hex_ec.Thm_Renaud2019_Parisian_Bridges_profileDifferentiability
import Theorems.hex_71.hex_08.Thm_Renaud2019_Parisian_Bridges_profileOriginJet
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Topology.Piecewise

open Filter Set MeasureTheory ProbabilityTheory AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section

open scoped Classical in

theorem Renaud2019.Parisian.Bridges.profileRegularity {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (p q : ℝ) (W : ℝ → ℝ) (hW : IsScaleFunction L q W) (b : ℝ)
    (hb : 0 ≤ b) (hgb : 0 < parisianDeriv L p q W b)
    (hmin : ∀ x ≥ 0, parisianDeriv L p q W b ≤ parisianDeriv L p q W x)
    (hWC : ContDiffOn ℝ 1 W (Ioi 0))
    (h0U : ¬ L.BoundedVariation → W 0 = 0)
    (hGau : 0 < L.σ →
      let D (x : ℝ) := if x = 0 then 2/L.σ^2 else deriv W x
      (∀ x ≥ 0, HasDerivWithinAt W (D x) (Ici 0) x) ∧ ContinuousOn D (Ici 0)) :
    let θ := phi L (p+q)
    let Z := parisianScale L p q W
    let g := parisianDeriv L p q W
    let f := barrierProfile L p q W b
    Continuous Z →
    (∀ x ≤ 0, Z x = Real.exp (θ*x)) →
    (∀ x > 0, HasDerivAt Z (g x) x) →
    HasDerivWithinAt Z (θ-p*W 0) (Ici 0) 0 →
    Continuous f ∧ ContDiffOn ℝ 1 f (Ici 0) ∧ ContDiffOn ℝ 2 f (Iic 0) ∧
    (¬ L.BoundedVariation → ContDiffOn ℝ 2 f (Ioi 0) ∧ DifferentiableAt ℝ f 0) ∧
    (0 < L.σ → ContDiffOn ℝ 2 f (Ici 0)) ∧
    (∀ x ≤ 0, f x = (g b)⁻¹*Real.exp (θ*x)) ∧
    HasDerivWithinAt f (g 0/g b) (Ici 0) 0 ∧
    (0 < L.σ → boundarySecond f 0 = if b = 0 then 0 else (θ*g 0-p*(2/L.σ^2))/g b) := by sorry

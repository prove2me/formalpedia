-- Prove2me | Theorems.hex_cb.hex_86.Thm_Renaud2019_Parisian_Bridges_killedGeneratorZeroBV
-- name    : Renaud2019.Parisian.Bridges.killedGeneratorZeroBV
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:54:01.584811+00:00
-- url     : https://prove2.me/theorems/cb864bf3-fab8-59ad-beee-5bd753510e55
-- title:
--   Bounded-variation generator at the reserve origin
-- statement:
--   Use the negative exponential branch, the right derivative and the finite first small-jump moment to identify the drift correction.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Ring
import Theorems.hex_e6.hex_51.Thm_AvramDividend_Classical_generator_exp_eq_psi
import Theorems.hex_10.hex_f6.Thm_AvramDividend_Classical_levyWeight_integrable
import Theorems.hex_4f.hex_44.Thm_AvramDividend_Classical_levy_exponential_generatorIntegrable_of_moment
import Theorems.hex_f4.hex_64.Thm_AvramDividend_Classical_levy_generatorIntegrable_const_mul
import Theorems.hex_9f.hex_96.Thm_AvramDividend_Classical_levy_generator_const_mul

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.killedGeneratorZeroBV {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (f : ℝ → ℝ) (p q θ k d : ℝ)
    (hBV : L.BoundedVariation) (hθ : 0 ≤ θ) (hψ : L.ψ θ = p + q)
    (hneg : ∀ y ≤ 0, f y = k*Real.exp (θ*y))
    (hright : HasDerivWithinAt f d (Ici 0) 0) :
    killedGenerator L p q f 0 = p*k + L.drift*(d-θ*k) := by sorry

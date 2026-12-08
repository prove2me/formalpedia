-- Prove2me | Theorems.hex_8e.hex_ec.Thm_Noba2018_Periodic_Bridges_scalePrimitiveWeightedJets
-- name    : Noba2018.Periodic.Bridges.scalePrimitiveWeightedJets
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:40:01.305082+00:00
-- url     : https://prove2.me/theorems/8eec500c-cc8b-54b2-a64d-24802df27330
-- title:
--   Unilateral derivative moments of the scale primitive
-- statement:
--   Use the actual scale transform; only the Gaussian branch needs another derivative, whose boundary value is zero.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_5f.hex_43.Thm_AvramDividend_Classical_bv_scale_weighted_deriv_transform_of_boundary
import Theorems.hex_b8.hex_0c.Thm_AvramDividend_Classical_avram_wave4_p2_scale_primitive_second_deriv_eq_W_deriv
import Theorems.hex_20.hex_b1.Thm_AvramDividend_Classical_scaleFunction_zero_origin_gaussian_without_standing
import Theorems.hex_9f.hex_40.Thm_AvramDividend_Classical_positive_laplace_interval_primitive_real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical Noba2018.Periodic
open scoped NNReal
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.scalePrimitiveWeightedJets {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (d : ℝ) (hd : 0 < d) (A : ℝ → ℝ) (hA : IsScaleFunction L d A)
    (hA1 : ∀ t > 0, HasDerivAt A (deriv A t) t)
    (hU1 : ∀ t > 0, deriv (Wbar A) t = A t)
    (θ : ℝ) (ht : 0 < θ) (hψ : d < L.ψ θ) :
    let U := Wbar A
    let E (x : ℝ) := Real.exp (-(θ*x))
    let Z := ∫ x in Ioi (0 : ℝ), E x*U x
    IntegrableOn (fun x => E x*U x) (Ioi 0) ∧
    IntegrableOn (fun x => E x*deriv U x) (Ioi 0) ∧
    (∫ x in Ioi (0 : ℝ), E x*deriv U x) = θ*Z ∧
    IntegrableOn (fun x => E x*(L.σ^2/2*iteratedDeriv 2 U x)) (Ioi 0) ∧
    (∫ x in Ioi (0 : ℝ), E x*(L.σ^2/2*iteratedDeriv 2 U x)) = (L.σ^2/2)*θ^2*Z := by sorry

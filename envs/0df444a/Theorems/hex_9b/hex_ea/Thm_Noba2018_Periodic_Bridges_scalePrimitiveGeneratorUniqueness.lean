-- Prove2me | Theorems.hex_9b.hex_ea.Thm_Noba2018_Periodic_Bridges_scalePrimitiveGeneratorUniqueness
-- name    : Noba2018.Periodic.Bridges.scalePrimitiveGeneratorUniqueness
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:38:01.76206+00:00
-- url     : https://prove2.me/theorems/9bea846e-a767-58a1-9f38-bd9bf4b57c98
-- title:
--   Generator of the scale primitive from its unilateral Laplace transform
-- statement:
--   The weighted generator of the scale primitive and the constant one have equal Laplace transforms beyond the positive root.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_e9.hex_1b.Thm_Noba2018_Periodic_Bridges_positive_root_and_scale_transform_domain
import Theorems.hex_83.hex_29.Thm_AvramDividend_Classical_continuousOn_Ioi_eq_of_laplace_eq_signed
import Theorems.hex_9f.hex_40.Thm_AvramDividend_Classical_positive_laplace_interval_primitive_real
import Theorems.hex_f8.hex_9e.Thm_AvramDividend_Classical_positive_laplace_constant_reference
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open MeasureTheory ProbabilityTheory Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.scalePrimitiveGeneratorUniqueness {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (d : ℝ) (hd : 0 < d) (V : ℝ → ℝ) (hV : IsScaleFunction L d V)
    (hC : ContinuousOn (discountedGenerator L d (Wbar V)) (Ioi 0))
    (hLap : ∀ θ > 0, d < L.ψ θ →
      IntegrableOn (fun x => Real.exp (-(θ*x))*discountedGenerator L d (Wbar V) x) (Ioi 0) ∧
        (∫ x in Ioi (0 : ℝ), Real.exp (-(θ*x))*discountedGenerator L d (Wbar V) x) =
          (L.ψ θ-d)*(∫ x in Ioi (0 : ℝ), Real.exp (-(θ*x))*Wbar V x)) :
    ∀ x > 0, discountedGenerator L d (Wbar V) x = 1 := by sorry

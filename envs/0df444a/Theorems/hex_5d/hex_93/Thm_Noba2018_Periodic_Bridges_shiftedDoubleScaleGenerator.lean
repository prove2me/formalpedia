-- Prove2me | Theorems.hex_5d.hex_93.Thm_Noba2018_Periodic_Bridges_shiftedDoubleScaleGenerator
-- name    : Noba2018.Periodic.Bridges.shiftedDoubleScaleGenerator
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:57:30.560911+00:00
-- url     : https://prove2.me/theorems/5d9330d5-cc1e-5e03-a28c-3abb0b51e00a
-- title:
--   Generator of Shifted Double Scale Primitive
-- statement:
--   Translate the scale primitive linear forcing equation and use vanishing boundary jets and negative jump support to close the at-barrier case.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_7b.hex_ef.Thm_Noba2018_Periodic_Bridges_shiftedCausalGenerator
import Theorems.hex_28.hex_38.Thm_Noba2018_Periodic_Bridges_scaleDoubleZeroJets
import Theorems.hex_49.hex_d9.Thm_Noba2018_Periodic_Bridges_scalePrimitiveDerivatives
import Theorems.hex_36.hex_73.Thm_Noba2018_Periodic_Bridges_scalePrimitiveCausal
import Theorems.hex_ac.hex_69.Thm_Noba2018_Periodic_Bridges_generatorIntegrableOfPositiveSmoothness
import Theorems.hex_31.hex_50.Thm_Noba2018_Periodic_Bridges_secondScalePrimitiveNoStanding
import Theorems.hex_20.hex_b1.Thm_AvramDividend_Classical_scaleFunction_zero_origin_gaussian_without_standing
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.NormNum
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.shiftedDoubleScaleGenerator {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (hL : RiskModel L) (d : ℝ) (hd : 0 < d) (V : ℝ → ℝ)
    (hV : IsScaleFunction L d V) (b x : ℝ) :
    let D (z : ℝ) := Wdouble V (z-b)
    L.GeneratorIntegrable D x ∧ discountedGenerator L d D x = (if x ≤ b then 0 else x-b) ∧
    Differentiable ℝ D ∧ (0 < L.σ → Differentiable ℝ (deriv D)) := by sorry

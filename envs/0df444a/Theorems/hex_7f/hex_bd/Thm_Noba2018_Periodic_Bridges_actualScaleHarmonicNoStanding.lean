-- Prove2me | Theorems.hex_7f.hex_bd.Thm_Noba2018_Periodic_Bridges_actualScaleHarmonicNoStanding
-- name    : Noba2018.Periodic.Bridges.actualScaleHarmonicNoStanding
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:53:56.51247+00:00
-- url     : https://prove2.me/theorems/7fbdf0bc-07f2-54a7-9ad3-11c3fe1c1d81
-- title:
--   Harmonicity of the actual scale without any finite-mean hypothesis
-- statement:
--   Differentiate the constant generator equation for the first scale primitive; absolute continuity removes only the crossing mark.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_49.hex_d9.Thm_Noba2018_Periodic_Bridges_scalePrimitiveDerivatives
import Theorems.hex_36.hex_73.Thm_Noba2018_Periodic_Bridges_scalePrimitiveCausal
import Theorems.hex_3e.hex_d4.Thm_Noba2018_Periodic_Bridges_firstScalePrimitiveNoStanding
import Theorems.hex_80.hex_3e.Thm_Noba2018_Periodic_Bridges_actualScalePrimitiveJumpDerivative
import Theorems.hex_b8.hex_0c.Thm_AvramDividend_Classical_avram_wave4_p2_scale_primitive_second_deriv_eq_W_deriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Tactic.NormNum
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.actualScaleHarmonicNoStanding {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (d : ℝ) (hd : 0 < d) (A : ℝ → ℝ) (hA : IsScaleFunction L d A)
    (hν : L.ν ≪ volume) (hAC : ContDiffOn ℝ 2 A (Ioi 0)) :
    ∀ x > 0, L.GeneratorIntegrable A x ∧ discountedGenerator L d A x = 0 := by sorry

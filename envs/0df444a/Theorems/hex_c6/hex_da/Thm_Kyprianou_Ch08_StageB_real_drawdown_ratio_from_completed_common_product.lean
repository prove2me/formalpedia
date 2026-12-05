-- Prove2me | Theorems.hex_c6.hex_da.Thm_Kyprianou_Ch08_StageB_real_drawdown_ratio_from_completed_common_product
-- name    : Kyprianou.Ch08.StageB.real_drawdown_ratio_from_completed_common_product
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:10:56.801135+00:00
-- url     : https://prove2.me/theorems/c6da0b48-3ba9-574d-a7dc-6f3d54630caf
-- title:
--   Exact real drawdown ratio from a completed common-clock model
-- statement:
--   When two path versions agree at all times outside one null event, their terminal drawdowns have the same Laplace transform at an independent exponential clock. The ratio identity on the completed unit-clock product therefore gives the real moment-generating-function identity on the product with the clock at its requested rate.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_25.hex_03.Def_AvramDividend_Classical_Reflection
import Theorems.hex_99.hex_22.Thm_AvramDividend_Classical_runningSup_eq_rawSup_nonneg
import Theorems.hex_ec.hex_fe.Thm_AvramDividend_Classical_levy_runningSup_joint_time_path_measurable
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Theorems.hex_cd.hex_e4.Thm_Kyprianou_Ch08_StageB_unit_exponential_calendar_product_measure

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
open Kyprianou.Ch06 Kyprianou.Ch08.StageB AvramDividend.Classical

/-- Convert the complex descending Wiener--Hopf ratio on the completed
common product into the exact real terminal-drawdown MGF identity. -/

theorem Kyprianou.Ch08.StageB.real_drawdown_ratio_from_completed_common_product {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)}
    (A : SpectrallyNegativeLevy P F)
    (X : ℝ≥0 → Ω → ℝ) (hpX : ∀ᵐ ω ∂P, ∀ t, X t ω = A.X t ω)
    (p β : ℝ) (hp : 0 < p)
    (kzero kβ : ℂ) (hkβ : kβ ≠ 0)
    (hr : let Q := P.prod (expMeasure 1)
      let C := NullMeasurableSpace (Ω × ℝ) Q
      let Y : ℝ≥0 → C → ℝ := fun t z => X t z.1
      let e : C → ℝ≥0 := fun z => (z.2 / p).toNNReal
      (∫ z, Complex.exp ((β : ℂ) * (↑(Y (e z) z - runningMaximum Y (e z) z) : ℂ))
        ∂Q.completion) = kzero / kβ) :
    mgf (fun z : Ω × ℝ =>
      -(AvramDividend.Classical.runningSup A z.2.toNNReal z.1 - A.X z.2.toNNReal z.1))
      (P.prod (expMeasure p)) β * kβ.re = kzero.re := by sorry

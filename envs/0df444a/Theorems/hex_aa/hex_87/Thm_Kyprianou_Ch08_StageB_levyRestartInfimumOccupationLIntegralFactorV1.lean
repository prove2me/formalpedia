-- Prove2me | Theorems.hex_aa.hex_87.Thm_Kyprianou_Ch08_StageB_levyRestartInfimumOccupationLIntegralFactorV1
-- name    : Kyprianou.Ch08.StageB.levyRestartInfimumOccupationLIntegralFactorV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:36:55.243579+00:00
-- url     : https://prove2.me/theorems/aa876af2-b733-54d0-902d-898acd81dac8
-- title:
--   Nonnegative integral factor for reflected occupation after a Lévy stop
-- statement:
--   For a bounded nonnegative stopped weight vanishing at infinite stopping times, the expected weighted future reflected occupation at an independent clock factors into the expected weight and the expected occupation from the same starting height.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_ef.hex_f7.Thm_Kyprianou_Ch08_StageB_levyRestartInfimumReflectedOccupationRewardV1
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory ProbabilityTheory Set Filter Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.levyRestartInfimumOccupationLIntegralFactorV1 {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 m) (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F)
    (hXm : ∀ t, Measurable (X t)) (τ : Ω → WithTop ℝ≥0) (hτ : MeasureTheory.IsStoppingTime F τ)
    (H : Ω → ℝ) (hH : Measurable[hτ.measurableSpace] H)
    (hHB : ∀ ω, 0 ≤ H ω ∧ H ω ≤ 1) (hHz : ∀ ω, τ ω = ⊤ → H ω = 0)
    (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] (x : ℝ) (hx : 0 ≤ x)
    (A : Set ℝ) (hA : MeasurableSet A) :
    let r (ω : Ω) := (τ ω).untopD 0
    let L (ω : Ω) := ν {t | reflectAtInf (fun u w => X (r ω + u) w - X (r ω) w) x t ω ∈ A}
    let Q (ω : Ω) := ν {t | reflectAtInf X x t ω ∈ A}
    (∫⁻ ω, ENNReal.ofReal (H ω) * L ω ∂P) =
      ENNReal.ofReal (∫ ω, H ω ∂P) * ∫⁻ ω, Q ω ∂P := by sorry

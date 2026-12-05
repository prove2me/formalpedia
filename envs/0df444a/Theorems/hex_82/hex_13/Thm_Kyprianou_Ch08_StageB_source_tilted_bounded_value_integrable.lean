-- Prove2me | Theorems.hex_82.hex_13.Thm_Kyprianou_Ch08_StageB_source_tilted_bounded_value_integrable
-- name    : Kyprianou.Ch08.StageB.source_tilted_bounded_value_integrable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:38:42.34561+00:00
-- url     : https://prove2.me/theorems/8213ae91-6961-5688-a2fa-b7f15b0621d8
-- title:
--   Integrability of a time-discounted finite-moment tilt at a bounded source stop
-- statement:
--   The exponential surplus tilt at a bounded stopping time is integrable for each finite real moment tilt at time one and each real deterministic discount.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_5a.hex_b7.Thm_Kyprianou_Ch08_StageB_source_real_tilt_density_martingale
import Theorems.hex_84.hex_e1.Thm_Kyprianou_Ch03_boundedStoppingDensityEventV1
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Tactic.Ring

set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

theorem Kyprianou.Ch08.StageB.source_tilted_bounded_value_integrable (Ω : Type) [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (D : SpectrallyNegativeModel Ω P)
    (F : Filtration ℝ≥0 m) (hF : HasCompletedNaturalFiltration P D F)
    (ψ : ℝ → ℝ) (hψ : IsFullMomentLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (q θ r : ℝ) (hθ : Integrable (fun w => Real.exp (θ * D.X 1 w)) P)
    (n : ℝ≥0) (ρ : Ω → ℝ≥0)
    (hρ : MeasureTheory.IsStoppingTime F (fun w => (ρ w : WithTop ℝ≥0))) (hb : ∀ w, ρ w ≤ n) :
    Integrable (fun w => Real.exp (-q*(ρ w : ℝ) + θ*(r+D.X (ρ w) w))) P := by sorry

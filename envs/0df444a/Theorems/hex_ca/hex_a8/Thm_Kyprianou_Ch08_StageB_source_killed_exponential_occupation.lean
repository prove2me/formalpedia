-- Prove2me | Theorems.hex_ca.hex_a8.Thm_Kyprianou_Ch08_StageB_source_killed_exponential_occupation
-- name    : Kyprianou.Ch08.StageB.source_killed_exponential_occupation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:40:39.795651+00:00
-- url     : https://prove2.me/theorems/caa825d0-49dd-553d-9e57-d1e94f5618ef
-- title:
--   Exact source exponential reward up to a strict two-sided exit
-- statement:
--   The source discounted occupation of the exponential test function before strict two-sided exit is integrable and equals that test against the actual killed interval scale density.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_5c.hex_34.Thm_Kyprianou_Ch08_StageB_source_result8_7_v2
import Theorems.hex_29.hex_7b.Thm_Kyprianou_Ch08_StageB_source_result81_filtered_avram_model
import Theorems.hex_e0.hex_1a.Thm_Kyprianou_Ch08_StageB_strict_passage_extended_clocks_measurable
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Theorems.hex_c5.hex_cd.Thm_Kyprianou_Ch08_StageB_nonnegative_killed_occupation_real_reward
import Theorems.hex_c1.hex_e8.Thm_Kyprianou_Ch08_StageB_source_killed_interval_density_nonnegative_all_q
import Theorems.hex_bf.hex_f4.Thm_Kyprianou_Ch08_StageB_killed_density_exponential_integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

theorem Kyprianou.Ch08.StageB.source_killed_exponential_occupation (Ω : Type) [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (D : SpectrallyNegativeModel Ω P)
    (ψ : ℝ → ℝ) (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (W : ℝ → ℝ → ℝ) (hW : HasSourceScaleFamily ψ W)
    (q θ r b : ℝ) (hq : 0 ≤ q) (hb : 0 < b) (hr : 0 ≤ r) (hrb : r ≤ b) :
    let τ := fun w => min (tauMinus (shifted D.X r) 0 w) (tauPlus (shifted D.X r) b w)
    let f := fun s : ℝ =>
      ∫ w in {w | (s.toNNReal : WithTop ℝ≥0) < τ w},
        Real.exp (-q * (s.toNNReal : ℝ) + θ * (r + D.X s.toNNReal w)) ∂P
    IntegrableOn f (Ioi (0 : ℝ)) volume ∧
      (∫ s in Ioi (0 : ℝ), f s) =
        ∫ y in (0 : ℝ)..b, Real.exp (θ*y) * killedIntervalDensity (W q) b r y := by sorry

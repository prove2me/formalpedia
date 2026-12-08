-- Prove2me | Theorems.hex_71.hex_fa.Thm_Noba2018_Periodic_Bridges_actualTiltedScaleLimit
-- name    : Noba2018.Periodic.Bridges.actualTiltedScaleLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:57:37.726168+00:00
-- url     : https://prove2.me/theorems/71faa160-ef6e-5cdc-828e-384f0e3f33e9
-- title:
--   Monotonicity and limit of the actual tilted scale
-- statement:
--   Transport the proved Chapter 8 tilted limit via uniqueness of the actual positive-discount scale and identify the inverse derivative.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_dd.hex_90.Thm_Kyprianou_Ch08_StageB_source_result8_1_v2
import Theorems.hex_b3.hex_07.Thm_Kyprianou_Ch08_StageB_p2m89_tilted_scale_limit
import Theorems.hex_77.hex_17.Thm_Noba2018_Periodic_Bridges_actualPhiInverseDerivative
import Theorems.hex_bb.hex_ca.Thm_Kyprianou_Ch10_Exercise102Repair_chapter_eight_source_model_of_avram
import Theorems.hex_45.hex_2a.Thm_Kyprianou_Ch10_Exercise102Repair_avram_source_is_levy_process
import Theorems.hex_14.hex_1a.Thm_LoeffenRenaud2010_Bridges_canonical_real_path_law
import Theorems.hex_3e.hex_c7.Thm_LoeffenRenaud2010_Bridges_positive_exponent_not_antitone
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Theorems.hex_f9.hex_71.Thm_AvramDividend_Classical_p2m81_bv_driftpos_eventual_psi_above_no_standing_public
import Theorems.hex_f0.hex_6e.Thm_AvramDividend_Classical_chat04_psi_eventually_gt_of_unbounded_variation
import Theorems.hex_fd.hex_bf.Thm_AvramDividend_Classical_continuousOn_Ioi_eq_of_laplace_eq
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology
set_option autoImplicit false
noncomputable section

theorem Noba2018.Periodic.Bridges.actualTiltedScaleLimit {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W) :
    MonotoneOn (fun x => Real.exp (-phi L q*x)*W x) (Ici 0) ∧
    Tendsto (fun x => Real.exp (-phi L q*x)*W x) atTop
      (𝓝 (1/deriv L.ψ (phi L q))) := by sorry

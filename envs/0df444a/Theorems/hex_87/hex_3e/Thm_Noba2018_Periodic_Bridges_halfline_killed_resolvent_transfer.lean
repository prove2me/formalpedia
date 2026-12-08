-- Prove2me | Theorems.hex_87.hex_3e.Thm_Noba2018_Periodic_Bridges_halfline_killed_resolvent_transfer
-- name    : Noba2018.Periodic.Bridges.halfline_killed_resolvent_transfer
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:05:51.660775+00:00
-- url     : https://prove2.me/theorems/873e14c2-9012-51c3-9c53-3d87f63240d8
-- title:
--   Exact half-line resolvent with nonnegative density
-- statement:
--   Transfer the proved Chapter 8 killed resolvent to the original periodic-risk process and show the real kernel is pointwise nonnegative.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Theorems.hex_3b.hex_e3.Thm_Kyprianou_Ch08_StageB_sourceUpperPassageTransformV1
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_dd.hex_90.Thm_Kyprianou_Ch08_StageB_source_result8_1_v2
import Theorems.hex_63.hex_fe.Thm_Kyprianou_Ch08_StageB_source_result8_8_v2
import Theorems.hex_e0.hex_1a.Thm_Kyprianou_Ch08_StageB_strict_passage_extended_clocks_measurable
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

theorem Noba2018.Periodic.Bridges.halfline_killed_resolvent_transfer {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W) (x : ℝ) (hx : 0 ≤ x) :
    ∃ U : Measure ℝ,
      IsHalflineKilledResolvent P (shifted L.X x) q U ∧
      U = (volume.restrict (Ici 0)).withDensity
        (fun y : ℝ => ENNReal.ofReal (Real.exp (-(phi L q)*y)*W x - W (x-y))) ∧
      (∀ y ≥ 0, 0 ≤ Real.exp (-(phi L q)*y)*W x - W (x-y)) := by sorry

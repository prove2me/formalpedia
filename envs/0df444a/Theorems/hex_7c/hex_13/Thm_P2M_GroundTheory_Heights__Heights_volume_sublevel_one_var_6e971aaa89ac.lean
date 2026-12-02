-- Prove2me | Theorems.hex_7c.hex_13.Thm_P2M_GroundTheory_Heights__Heights_volume_sublevel_one_var_6e971aaa89ac
-- name    : P2M_GroundTheory_Heights__Heights_volume_sublevel_one_var_6e971aaa89ac
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T09:37:44.259158+00:00
-- url     : https://prove2.me/theorems/7c130a14-0277-5c8f-bb5a-f533e60b0ea6
-- title:
--   P2 M Ground Theory Heights  Heights volume sublevel one var 6e971aaa89ac: P2 M Ground Theory Heights  Heights volume sublevel one var 6e971aaa89ac
-- statement:
--   The P2 M Ground Theory Heights  Heights volume sublevel one var 6e971aaa89ac construction uses the P2 M Ground Theory Heights  Heights volume sublevel one var 6e971aaa89ac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PPolySublevel.lean#L28-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PPolySublevel.lean#L28-L104

import Mathlib
import Definitions.hex_b6.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StatementsArea
import Definitions.hex_e4.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_IsAddHaarMeasureHausdorffMeasureEuclideanSpaceCo
import Definitions.hex_db.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PPolySublevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MeasureTheory MvPolynomial
open scoped ENNReal
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_volume_sublevel_one_var_6e971aaa89ac (p : Polynomial ℂ) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (ha : η < ‖p.leadingCoeff‖ ^ 2) :
    volume {z : ℂ | ‖p.eval z‖ ≤ η} ≤
      ENNReal.ofReal (4 * Real.pi * p.natDegree * η ^ ((p.natDegree : ℝ)⁻¹)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«volume_sublevel_one_var» := P2M_GroundTheory_Heights__Heights_volume_sublevel_one_var_6e971aaa89ac

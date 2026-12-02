-- Prove2me | Theorems.hex_8a.hex_72.Thm_P2M_GroundTheory_Heights__Heights_polySublevel_zero_6776031a4306
-- name    : P2M_GroundTheory_Heights__Heights_polySublevel_zero_6776031a4306
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T09:37:33.408378+00:00
-- url     : https://prove2.me/theorems/8a72fd02-65c2-53d1-a18d-a6ceb67f2a5d
-- title:
--   P2 M Ground Theory Heights  Heights poly Sublevel zero 6776031a4306: P2 M Ground Theory Heights  Heights poly Sublevel zero 6776031a4306
-- statement:
--   The P2 M Ground Theory Heights  Heights poly Sublevel zero 6776031a4306 construction uses the P2 M Ground Theory Heights  Heights poly Sublevel zero 6776031a4306 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PPolySublevel.lean#L106-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PPolySublevel.lean#L106-L129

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

theorem P2M_GroundTheory_Heights__Heights_polySublevel_zero_6776031a4306 (Q : MvPolynomial (Fin 0) ℂ) (hQ : Q ≠ 0) (R : ℝ) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ η : ℝ, 0 < η → η ≤ 1 →
      volume {x : Fin 0 → ℂ | x ∈ Metric.ball 0 R ∧ ‖eval x Q‖ ≤ η} ≤ ENNReal.ofReal (C * η ^ α) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«polySublevel_zero» := P2M_GroundTheory_Heights__Heights_polySublevel_zero_6776031a4306

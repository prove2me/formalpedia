-- Prove2me | Theorems.hex_93.hex_7a.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_map_hausdorffMeasure_euclideanSpace_apply_84432e6112db
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_map_hausdorffMeasure_euclideanSpace_apply_84432e6112db
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:30:34.764067+00:00
-- url     : https://prove2.me/theorems/937a4c75-af2a-5e3d-9891-7272e958c65d
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Complex Sets map hausdorff Measure euclidean Space apply 84432e6112db: P2 M Ground Theory Heights  Heights Indefinite Row Side Full H
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Complex Sets map hausdorff Measure euclidean Space apply 84432e6112db construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Complex Sets map hausdorff Measure euclidean Space apply 84432e6112db property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/IsAddHaarMeasureHausdorffMeasureEuclideanSpaceCo.lean#L22-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/IsAddHaarMeasureHausdorffMeasureEuclideanSpaceCo.lean#L22-L26

import Mathlib
import Definitions.hex_b6.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StatementsArea
import Definitions.hex_e4.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_RingKrullDimQuotBotOne
import Definitions.hex_e4.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_IsAddHaarMeasureHausdorffMeasureEuclideanSpaceCo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.ComplexSets
open MvPolynomial MeasureTheory Measure
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_map_hausdorffMeasure_euclideanSpace_apply_84432e6112db (d : ℕ) (s : Set (Fin d → ℂ)) :
    (μH[((2 * d : ℕ) : ℝ)] : Measure (EuclideanSpace ℂ (Fin d))).map
        (EuclideanSpace.equiv (Fin d) ℂ) s =
      μH[((2 * d : ℕ) : ℝ)] (EuclideanSpace.equiv (Fin d) ℂ ⁻¹' s) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«ComplexSets».«map_hausdorffMeasure_euclideanSpace_apply» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_map_hausdorffMeasure_euclideanSpace_apply_84432e6112db

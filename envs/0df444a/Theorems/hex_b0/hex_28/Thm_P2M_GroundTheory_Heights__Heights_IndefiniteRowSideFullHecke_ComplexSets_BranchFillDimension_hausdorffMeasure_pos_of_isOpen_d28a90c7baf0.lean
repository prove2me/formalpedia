-- Prove2me | Theorems.hex_b0.hex_28.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_BranchFillDimension_hausdorffMeasure_pos_of_isOpen_d28a90c7baf0
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_BranchFillDimension_hausdorffMeasure_pos_of_isOpen_d28a90c7baf0
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T18:12:42.433283+00:00
-- url     : https://prove2.me/theorems/b02872d7-ae42-5b5b-b04d-25a3df196668
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Complex Sets Branch Fill Dimension hausdorff Measure pos of is Open d28a90c7baf0: P2 M Ground Theory Heights  Heights Indefinite Row
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Complex Sets Branch Fill Dimension hausdorff Measure pos of is Open d28a90c7baf0 construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Complex Sets Branch Fill Dimension hausdorff Measure pos of is Open d28a90c7baf0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PBranchFillDimension.lean#L19-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PBranchFillDimension.lean#L19-L24

import Mathlib
import Definitions.hex_b6.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StBranchFillDimension
import Definitions.hex_f3.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StHolomorphicFibreInfinite
import Definitions.hex_db.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCriticalImageNull
import Definitions.hex_8e.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PFiniteMapOpen
import Definitions.hex_68.hex_f8.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PVanishNearPoint
import Definitions.hex_17.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PFibreBound
import Definitions.hex_88.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PLinearNoetherNormalization
import Definitions.hex_2b.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PBranchFillDimension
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
open MvPolynomial Topology MeasureTheory
noncomputable section
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.ComplexSets.BranchFillDimension

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_BranchFillDimension_hausdorffMeasure_pos_of_isOpen_d28a90c7baf0 {d : ℕ} {V : Set (Fin d → ℂ)} (hV : IsOpen V)
    (hne : V.Nonempty) : 0 < μH[((2 * d : ℕ) : ℝ)] V := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«ComplexSets».«BranchFillDimension».«hausdorffMeasure_pos_of_isOpen» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_BranchFillDimension_hausdorffMeasure_pos_of_isOpen_d28a90c7baf0

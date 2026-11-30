-- Prove2me | Theorems.hex_a2.hex_f0.Thm_P2M_GroundTheory_Heights__Heights_VarietySlabMeasure_proof_46c66acc82c1
-- name    : P2M_GroundTheory_Heights__Heights_VarietySlabMeasure_proof_46c66acc82c1
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T13:42:29.186433+00:00
-- url     : https://prove2.me/theorems/a2f0b024-ce05-4453-898c-8f2bcdddad45
-- title:
--   P2 M Ground Theory Heights  Heights Variety Slab Measure proof 46c66acc82c1: P2 M Ground Theory Heights  Heights Variety Slab Measure proof 46c66acc82c1
-- statement:
--   The P2 M Ground Theory Heights  Heights Variety Slab Measure proof 46c66acc82c1 construction uses the P2 M Ground Theory Heights  Heights Variety Slab Measure proof 46c66acc82c1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PVarietySlabMeasure.lean#L45-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PVarietySlabMeasure.lean#L45-L144

import Mathlib
import Definitions.hex_b3.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StVarietySlabMeasure
import Definitions.hex_44.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StVarietyProjectionMass
import Definitions.hex_6e.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_Statements
import Definitions.hex_45.hex_73.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StFiniteProjectionsGeneric
import Definitions.hex_e4.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_RingKrullDimQuotBotOne
import Definitions.hex_16.hex_a7.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_AffineOfCone
import Definitions.hex_fd.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PNullSmaller
import Definitions.hex_17.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PFibreBound
import Definitions.hex_7a.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PVarietySlabMeasure
import Theorems.hex_09.hex_b4.Thm_P2M_GroundTheory_Heights__Heights_ComplexSets_FibreBound_proof_4038dff927b3
import Theorems.hex_3a.hex_a0.Thm_P2M_GroundTheory_Heights__Heights_NullSmaller_proof_15fa22cfb07c
import Theorems.hex_81.hex_52.Thm_P2M_GroundTheory_Heights__Heights_ZeroLocusDimH_proof_0dafe800e45e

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
open MvPolynomial MeasureTheory
open scoped ENNReal
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_VarietySlabMeasure_proof_46c66acc82c1 (hG : ComplexSets.FiniteProjectionsGeneric.Statement)
    (hW : VarietyProjectionMass.Statement) (hP : IndefiniteRowSideFullHecke.ComplexSets.PolySublevel.Statement) :
    VarietySlabMeasure.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«VarietySlabMeasure».«proof» := P2M_GroundTheory_Heights__Heights_VarietySlabMeasure_proof_46c66acc82c1

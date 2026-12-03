-- Prove2me | Theorems.hex_af.hex_ff.Thm_P2M_GroundTheory_Heights__Heights_Targets_NefCountAlongMultiples_proof_c27cf8bcbcd1
-- name    : P2M_GroundTheory_Heights__Heights_Targets_NefCountAlongMultiples_proof_c27cf8bcbcd1
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T23:44:33.228177+00:00
-- url     : https://prove2.me/theorems/afff98fd-e29f-52eb-81c5-1b909fc1244b
-- title:
--   P2 M Ground Theory Heights  Heights Targets Nef Count Along Multiples proof c27cf8bcbcd1: P2 M Ground Theory Heights  Heights Targets Nef Count Along Multiples proof c27cf8bcbcd1
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Nef Count Along Multiples proof c27cf8bcbcd1 construction uses the P2 M Ground Theory Heights  Heights Targets Nef Count Along Multiples proof c27cf8bcbcd1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PNefCountAlongMultiples.lean#L235-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PNefCountAlongMultiples.lean#L235-L249

import Mathlib
import Definitions.hex_6c.hex_56.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsNefCountAlongMultiples
import Definitions.hex_46.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsAmpleCountAlongMultiples
import Definitions.hex_31.hex_9c.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsNefCountDimZero
import Definitions.hex_2b.hex_56.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenDegGeomDeg
import Definitions.hex_9b.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PConstantShift
import Definitions.hex_dd.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IsSemipositiveRelConstShift
import Definitions.hex_fc.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_CharacterNondegenerate
import Definitions.hex_96.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_CoeffLeOfEvalLeMul
import Definitions.hex_9f.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PNefCountAlongMultiples
import Theorems.hex_7f.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ArithmeticVolumeDegreeZero_proof_52cf28916897
import Theorems.hex_5f.hex_f3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ConstantShift_proof_a5e476ddade5
import Theorems.hex_b9.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_G4_proof_45e4e3e1c269
import Theorems.hex_fd.hex_5e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_G6_proof_f55be4f8a177
import Theorems.hex_01.hex_a5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NefOnGenericOfSemipos_proof_a7229eba716d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Topology
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.Targets.NefCountAlongMultiples

theorem P2M_GroundTheory_Heights__Heights_Targets_NefCountAlongMultiples_proof_c27cf8bcbcd1 (hG2 : G2.Statement) (hAC : AmpleCountAlongMultiples.Statement) (hGD : GenDegGeomDeg.Statement)
    (hPk : PackingStatement) (hZ : NefCountDimZero.Statement) (hN : ShiftNefBig.Statement)
    (hV : ShiftVolumeBound.Statement) (hI : ShiftIntersectionPolynomial.Statement)
    (hG : ShiftDegreePolynomial.Statement) : NefCountAlongMultiples.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«NefCountAlongMultiples».«proof» := P2M_GroundTheory_Heights__Heights_Targets_NefCountAlongMultiples_proof_c27cf8bcbcd1

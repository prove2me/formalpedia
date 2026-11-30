-- Prove2me | Theorems.hex_c6.hex_68.Thm_P2M_GroundTheory_Heights__Heights_SliceRegTail_proof_05dd17c5c553
-- name    : P2M_GroundTheory_Heights__Heights_SliceRegTail_proof_05dd17c5c553
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T13:37:41.834719+00:00
-- url     : https://prove2.me/theorems/c668f409-1e67-544f-a2b9-e5e979deb116
-- title:
--   P2 M Ground Theory Heights  Heights Slice Reg Tail proof 05dd17c5c553: P2 M Ground Theory Heights  Heights Slice Reg Tail proof 05dd17c5c553
-- statement:
--   The P2 M Ground Theory Heights  Heights Slice Reg Tail proof 05dd17c5c553 construction uses the P2 M Ground Theory Heights  Heights Slice Reg Tail proof 05dd17c5c553 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceRegTail.lean#L28-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceRegTail.lean#L28-L53

import Mathlib
import Definitions.hex_01.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceRegTail
import Definitions.hex_87.hex_0f.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceRegVarBound
import Definitions.hex_da.hex_b2.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceRegTailMass
import Definitions.hex_84.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceCutTailMass
import Definitions.hex_dd.hex_31.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceRegTail
import Theorems.hex_a4.hex_64.Thm_P2M_GroundTheory_Heights__Heights_ConeLogBound_proof_ab4a666aa1df
import Theorems.hex_c8.hex_a8.Thm_P2M_GroundTheory_Heights__Heights_FsLogSmul_proof_706c8ded022f
import Theorems.hex_b6.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_SliceSectionMass_proof_139e377538c6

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
open MvPolynomial Filter Topology Matrix ComplexSets

theorem P2M_GroundTheory_Heights__Heights_SliceRegTail_proof_05dd17c5c553 (hB : SliceRegVarBound.Statement) (hT : SliceRegTailMass.Statement)
    (hM : SliceCutTailMass.Statement) : SliceRegTail.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SliceRegTail».«proof» := P2M_GroundTheory_Heights__Heights_SliceRegTail_proof_05dd17c5c553

-- Prove2me | Theorems.hex_86.hex_35.Thm_P2M_GroundTheory_Heights__Heights_Targets_NefCountLower_proof_df7d2f8f9f9a
-- name    : P2M_GroundTheory_Heights__Heights_Targets_NefCountLower_proof_df7d2f8f9f9a
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T00:44:57.469062+00:00
-- url     : https://prove2.me/theorems/863529cb-ad5f-5881-bc43-cbef58f95ed5
-- title:
--   P2 M Ground Theory Heights  Heights Targets Nef Count Lower proof df7d2f8f9f9a: P2 M Ground Theory Heights  Heights Targets Nef Count Lower proof df7d2f8f9f9a
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Nef Count Lower proof df7d2f8f9f9a construction uses the P2 M Ground Theory Heights  Heights Targets Nef Count Lower proof df7d2f8f9f9a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PNefCountLower.lean#L60-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PNefCountLower.lean#L60-L101

import Mathlib
import Definitions.hex_5c.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsNefCountLower
import Definitions.hex_6c.hex_56.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsNefCountAlongMultiples
import Definitions.hex_50.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsNefSmallSectionEventually
import Definitions.hex_91.hex_10.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBoundedMul
import Definitions.hex_b8.hex_eb.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ExistsCoordNeZero
import Definitions.hex_82.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PNefCountLower
import Theorems.hex_01.hex_a5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NefOnGenericOfSemipos_proof_a7229eba716d
import Theorems.hex_d0.hex_69.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBoundedMul_proof_67bb824a797b
import Theorems.hex_6b.hex_de.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SuccessiveMinimaSpan_proof_17d7ea460ced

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

theorem P2M_GroundTheory_Heights__Heights_Targets_NefCountLower_proof_df7d2f8f9f9a (hM : NefCountAlongMultiples.Statement) (hS : NefSmallSectionEventually.Statement)
    (hPk : PackingStatement) : NefCountLower.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«NefCountLower».«proof» := P2M_GroundTheory_Heights__Heights_Targets_NefCountLower_proof_df7d2f8f9f9a

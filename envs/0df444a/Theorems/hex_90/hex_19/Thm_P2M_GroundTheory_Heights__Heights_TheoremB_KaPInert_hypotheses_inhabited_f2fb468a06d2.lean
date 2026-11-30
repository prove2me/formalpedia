-- Prove2me | Theorems.hex_90.hex_19.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_KaPInert_hypotheses_inhabited_f2fb468a06d2
-- name    : P2M_GroundTheory_Heights__Heights_TheoremB_KaPInert_hypotheses_inhabited_f2fb468a06d2
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T09:01:05.307927+00:00
-- url     : https://prove2.me/theorems/901976ca-f412-4a60-9c34-76abe75bd943
-- title:
--   P2 M Ground Theory Heights  Heights Theorem B Ka PInert hypotheses inhabited f2fb468a06d2: P2 M Ground Theory Heights  Heights Theorem B Ka PInert hypotheses inhabited f2fb468a06d2
-- statement:
--   The P2 M Ground Theory Heights  Heights Theorem B Ka PInert hypotheses inhabited f2fb468a06d2 construction uses the P2 M Ground Theory Heights  Heights Theorem B Ka PInert hypotheses inhabited f2fb468a06d2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/StatementsEnd.lean#L363-L365
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/StatementsEnd.lean#L363-L365

import Mathlib
import Definitions.hex_ae.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_Statements
import Definitions.hex_b5.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsEnd
import Theorems.hex_d5.hex_1c.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_CharacterBound_hypotheses_inhabited_d27e13b1c390
import Theorems.hex_e1.hex_63.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_LemmaA_hypotheses_inhabited_db910e8699fe
import Theorems.hex_d8.hex_6e.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_PlueckerHadamard_hypotheses_inhabited_af9d0b9b23c8
import Theorems.hex_d6.hex_30.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_SchurPowerSumCoefficient_hypotheses_inhabited_32aa544f21a3
import Theorems.hex_54.hex_99.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_Section2_hypotheses_inhabited_2342196bac3b
import Theorems.hex_79.hex_65.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_Section3_hypotheses_inhabited_6b2680fde2e6
import Theorems.hex_d6.hex_cf.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_SmallRankBound_hypotheses_inhabited_4ec382f0f031
import Theorems.hex_22.hex_84.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_CompactRootVanishes_hypotheses_inhabited_8e5c3fc6f006
import Theorems.hex_11.hex_5c.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_DecompositionBound_hypotheses_inhabited_3782fe01632f
import Theorems.hex_4c.hex_f5.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_DegVanishesOnWall_hypotheses_inhabited_856395b96dd9
import Theorems.hex_65.hex_5c.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_DelDividesV_hypotheses_inhabited_201bd3d0b979
import Theorems.hex_f1.hex_a9.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_KRationalDense_hypotheses_inhabited_f2ec2e0ac3ed
import Theorems.hex_4a.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_PolarisationBound_hypotheses_inhabited_32eb48fb7600
import Theorems.hex_05.hex_58.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_PolyVanishesOnHyperplane_hypotheses_inhabited_2ef4b25abd3a
import Theorems.hex_8a.hex_42.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_ShFormula_hypotheses_inhabited_d676043f067b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.TheoremB
open MvPolynomial Finset Filter Topology
variable (d : IndexData)
variable {d}

theorem P2M_GroundTheory_Heights__Heights_TheoremB_KaPInert_hypotheses_inhabited_f2fb468a06d2 :
    Nat.Prime 2 ∧ IsFrobLike d1 (conjPerm d1) ∧ IsInertFrob d1 (conjPerm d1) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«TheoremB».«KaPInert».«hypotheses_inhabited» := P2M_GroundTheory_Heights__Heights_TheoremB_KaPInert_hypotheses_inhabited_f2fb468a06d2

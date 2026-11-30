-- Prove2me | Theorems.hex_83.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_FlagEq_rho_degree_cfc9f82bd5ec
-- name    : P2M_GroundTheory_Heights__Heights_RestTerms_FlagEq_rho_degree_cfc9f82bd5ec
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T04:19:26.162805+00:00
-- url     : https://prove2.me/theorems/83c9c64e-c959-4f6e-8c89-d30b49ff311a
-- title:
--   P2 M Ground Theory Heights  Heights Rest Terms Flag Eq rho degree cfc9f82bd5ec: P2 M Ground Theory Heights  Heights Rest Terms Flag Eq rho degree cfc9f82bd5ec
-- statement:
--   The P2 M Ground Theory Heights  Heights Rest Terms Flag Eq rho degree cfc9f82bd5ec construction uses the P2 M Ground Theory Heights  Heights Rest Terms Flag Eq rho degree cfc9f82bd5ec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/RemainderTerms/CoeffRenameProdCongrRight.lean#L111-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/RemainderTerms/CoeffRenameProdCongrRight.lean#L111-L117

import Mathlib
import Definitions.hex_24.hex_43.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_Statements
import Definitions.hex_c0.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_StatementsFlag
import Definitions.hex_35.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_AltCoeff
import Definitions.hex_34.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_IsFlagIntegralOne
import Definitions.hex_bb.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_CoeffRenameProdCongrRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.RestTerms
open MvPolynomial Finset
noncomputable section
open GroundTheory.Heights₂.Heights.RestTerms.FlagEq
variable {f N : ℕ}

theorem P2M_GroundTheory_Heights__Heights_RestTerms_FlagEq_rho_degree_cfc9f82bd5ec (f N : ℕ) : (rho f N).degree = f * (N * (N - 1) / 2) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«RestTerms».«FlagEq».«rho_degree» := P2M_GroundTheory_Heights__Heights_RestTerms_FlagEq_rho_degree_cfc9f82bd5ec

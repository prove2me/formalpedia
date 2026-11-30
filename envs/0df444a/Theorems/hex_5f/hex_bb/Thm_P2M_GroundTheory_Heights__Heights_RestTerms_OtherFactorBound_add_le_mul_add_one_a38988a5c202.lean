-- Prove2me | Theorems.hex_5f.hex_bb.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_OtherFactorBound_add_le_mul_add_one_a38988a5c202
-- name    : P2M_GroundTheory_Heights__Heights_RestTerms_OtherFactorBound_add_le_mul_add_one_a38988a5c202
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T04:20:56.495241+00:00
-- url     : https://prove2.me/theorems/5fbb7fa3-8c26-46c6-b1ef-645dcde9ecf3
-- title:
--   P2 M Ground Theory Heights  Heights Rest Terms Other Factor Bound add le mul add one a38988a5c202: P2 M Ground Theory Heights  Heights Rest Terms Other Factor Bound add le mul add one a38988a5c202
-- statement:
--   The P2 M Ground Theory Heights  Heights Rest Terms Other Factor Bound add le mul add one a38988a5c202 construction uses the P2 M Ground Theory Heights  Heights Rest Terms Other Factor Bound add le mul add one a38988a5c202 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/RemainderTerms/POtherFactorBound.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/RemainderTerms/POtherFactorBound.lean#L15-L19

import Mathlib
import Definitions.hex_24.hex_43.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_Statements
import Definitions.hex_5b.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_StatementsTop
import Definitions.hex_a6.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_PowerSums
import Definitions.hex_5c.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_POtherFactorBound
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
open GroundTheory.Heights₂.Heights.RestTerms
open MvPolynomial Finset
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_RestTerms_OtherFactorBound_add_le_mul_add_one_a38988a5c202 {r a : ℕ} (hr : 1 ≤ r) (ha : 1 ≤ a) :
    r + a ≤ r * a + 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«RestTerms».«OtherFactorBound».«add_le_mul_add_one» := P2M_GroundTheory_Heights__Heights_RestTerms_OtherFactorBound_add_le_mul_add_one_a38988a5c202

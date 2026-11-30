-- Prove2me | Theorems.hex_5f.hex_d5.Thm_P2M_GroundTheory_Heights__Heights_RestCutCaseCompare_proof_4b6218470eeb
-- name    : P2M_GroundTheory_Heights__Heights_RestCutCaseCompare_proof_4b6218470eeb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T08:57:43.956422+00:00
-- url     : https://prove2.me/theorems/5fd5a391-0a76-428c-87c3-e7bf7018797d
-- title:
--   P2 M Ground Theory Heights  Heights Rest Cut Case Compare proof 4b6218470eeb: P2 M Ground Theory Heights  Heights Rest Cut Case Compare proof 4b6218470eeb
-- statement:
--   The P2 M Ground Theory Heights  Heights Rest Cut Case Compare proof 4b6218470eeb construction uses the P2 M Ground Theory Heights  Heights Rest Cut Case Compare proof 4b6218470eeb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PRestCutCaseCompare.lean#L9-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PRestCutCaseCompare.lean#L9-L22

import Mathlib
import Definitions.hex_3f.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsRest
import Definitions.hex_e9.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PRestCutCaseCompare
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
open MvPolynomial

theorem P2M_GroundTheory_Heights__Heights_RestCutCaseCompare_proof_4b6218470eeb (h₁ : RestTerms.SameFactorBound.Statement)
    (h₂ : RestCutRestHom.Statement) (h₃ : RestCutStairNonzero.Statement)
    (h₄ : RestCutCompare.Statement) (h₅ : RestCutCompareReal.Statement) :
    RestCutCaseCompare.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«RestCutCaseCompare».«proof» := P2M_GroundTheory_Heights__Heights_RestCutCaseCompare_proof_4b6218470eeb

-- Prove2me | Theorems.hex_ca.hex_55.Thm_GlobalTheory_SignedHC_GridData_merged_word_strict_anti
-- name    : GlobalTheory.SignedHC.GridData.merged_word_strict_anti
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:58:39.413149+00:00
-- url     : https://prove2.me/theorems/ca55345e-e27c-5f09-93dc-60abb0e54f92
-- title:
--   Grid Data: merged word strict anti
-- statement:
--   The Grid Data construction uses the merged word strict anti property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/InterlacedSignedParameters.lean#L51-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/InterlacedSignedParameters.lean#L51-L59

import Mathlib
import Definitions.hex_72.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ProjExists
import Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StrictInterlaceIffDescEnum
import Definitions.hex_e5.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InterlacedSignedParameters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.Theta
open GlobalTheory GlobalTheory.SignedHC GlobalTheory.SignedHC.GridData

theorem GlobalTheory.SignedHC.GridData.merged_word_strict_anti (G : GridData) (hga : 0 < G.ga) (hvb : 1 ≤ G.v G.k + G.b 1) {p p' : ℕ} (h : p < p')
    (hp' : p' ≤ 2 * G.m + 2 * (G.k - 1)) : G.mergedDecreasingWordPiZeroDZero p' < G.mergedDecreasingWordPiZeroDZero p := by sorry

-- Prove2me | Theorems.hex_69.hex_cf.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_rankLie_bounds_1ab262b01510
-- name    : P2M_GroundTheory_Heights__Heights_TheoremB_rankLie_bounds_1ab262b01510
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:54:06.547859+00:00
-- url     : https://prove2.me/theorems/69cf752b-ca08-53c2-8d8b-7e68c2ad1986
-- title:
--   P2 M Ground Theory Heights  Heights Theorem B rank Lie bounds 1ab262b01510: P2 M Ground Theory Heights  Heights Theorem B rank Lie bounds 1ab262b01510
-- statement:
--   The P2 M Ground Theory Heights  Heights Theorem B rank Lie bounds 1ab262b01510 construction uses the P2 M Ground Theory Heights  Heights Theorem B rank Lie bounds 1ab262b01510 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/PKaPBound.lean#L9-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/PKaPBound.lean#L9-L20

import Mathlib
import Definitions.hex_b5.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsEnd
import Definitions.hex_ae.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PKaPBound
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

theorem P2M_GroundTheory_Heights__Heights_TheoremB_rankLie_bounds_1ab262b01510 (d : IndexData) (e : Emb d) :
    1 ≤ (rankLie d e : ℝ) ∧ (rankLie d e : ℝ) ≤ d.N := by sorry

alias «GroundTheory».«Heights₂».«Heights».«TheoremB».«rankLie_bounds» := P2M_GroundTheory_Heights__Heights_TheoremB_rankLie_bounds_1ab262b01510

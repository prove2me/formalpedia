-- Prove2me | Theorems.hex_d1.hex_e5.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_card_lowerIdx_filter_a0a03cdb191e
-- name    : P2M_GroundTheory_Heights__Heights_TheoremB_card_lowerIdx_filter_a0a03cdb191e
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:54:45.73058+00:00
-- url     : https://prove2.me/theorems/d1e51fb9-0135-4e42-9e28-4f3d1e1250a8
-- title:
--   P2 M Ground Theory Heights  Heights Theorem B card lower Idx filter a0a03cdb191e: P2 M Ground Theory Heights  Heights Theorem B card lower Idx filter a0a03cdb191e
-- statement:
--   The P2 M Ground Theory Heights  Heights Theorem B card lower Idx filter a0a03cdb191e construction uses the P2 M Ground Theory Heights  Heights Theorem B card lower Idx filter a0a03cdb191e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/SingleDecompIsHomDecomp.lean#L52-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/SingleDecompIsHomDecomp.lean#L52-L56

import Mathlib
import Definitions.hex_b5.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsEnd
import Definitions.hex_24.hex_2b.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_SingleDecompIsHomDecomp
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

theorem P2M_GroundTheory_Heights__Heights_TheoremB_card_lowerIdx_filter_a0a03cdb191e (d : IndexData) :
    (univ.filter (fun i : Fin d.N => i.val < d.j)).card = d.j := by sorry

alias «GroundTheory».«Heights₂».«Heights».«TheoremB».«card_lowerIdx_filter» := P2M_GroundTheory_Heights__Heights_TheoremB_card_lowerIdx_filter_a0a03cdb191e

-- Prove2me | Theorems.hex_aa.hex_3c.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_RatioFieldSpan_div_mem_adjoin_bbc51ace1970
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_RatioFieldSpan_div_mem_adjoin_bbc51ace1970
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:53:21.401804+00:00
-- url     : https://prove2.me/theorems/aa3c1668-5c32-49e6-bb3c-07ffbbf7a3fd
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Ratio Field Span div mem adjoin bbc51ace1970: P2 M Ground Theory Heights  Heights Lower Bound Free Ratio Field Span div mem adjoin bbc51ace1970
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Ratio Field Span div mem adjoin bbc51ace1970 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Ratio Field Span div mem adjoin bbc51ace1970 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PRatioFieldSpan.lean#L13-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PRatioFieldSpan.lean#L13-L26

import Mathlib
import Definitions.hex_2b.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsRatioFieldSpan
import Definitions.hex_c3.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PRatioFieldSpan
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open GroundTheory.Heights₂.Heights.LowerBoundFree.RatioFieldSpan
variable {F M : Type} [Field F] [Field M] [Algebra F M]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_RatioFieldSpan_div_mem_adjoin_bbc51ace1970 {I : Type} (u : I → M) (v : M) {x : M}
    (hx : x ∈ Submodule.span F (Set.range u)) :
    x / v ∈ IntermediateField.adjoin F (Set.range fun i => u i / v) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«RatioFieldSpan».«div_mem_adjoin» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_RatioFieldSpan_div_mem_adjoin_bbc51ace1970

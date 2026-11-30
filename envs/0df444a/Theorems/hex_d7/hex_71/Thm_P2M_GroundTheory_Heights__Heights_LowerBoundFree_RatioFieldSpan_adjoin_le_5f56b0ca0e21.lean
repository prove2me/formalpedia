-- Prove2me | Theorems.hex_d7.hex_71.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_RatioFieldSpan_adjoin_le_5f56b0ca0e21
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_RatioFieldSpan_adjoin_le_5f56b0ca0e21
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:53:02.622642+00:00
-- url     : https://prove2.me/theorems/d7710cb6-5999-4678-82f0-91d83f0f9163
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Ratio Field Span adjoin le 5f56b0ca0e21: P2 M Ground Theory Heights  Heights Lower Bound Free Ratio Field Span adjoin le 5f56b0ca0e21
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Ratio Field Span adjoin le 5f56b0ca0e21 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Ratio Field Span adjoin le 5f56b0ca0e21 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PRatioFieldSpan.lean#L28-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PRatioFieldSpan.lean#L28-L41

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_RatioFieldSpan_adjoin_le_5f56b0ca0e21 {I J : Type} (u : I → M) (w : J → M) (v v' : M)
    (hw : ∀ j, w j ∈ Submodule.span F (Set.range u)) (hv' : v' ∈ Submodule.span F (Set.range u))
    (hv : v ≠ 0) (hv'0 : v' ≠ 0) :
    IntermediateField.adjoin F (Set.range fun j => w j / v') ≤
      IntermediateField.adjoin F (Set.range fun i => u i / v) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«RatioFieldSpan».«adjoin_le» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_RatioFieldSpan_adjoin_le_5f56b0ca0e21

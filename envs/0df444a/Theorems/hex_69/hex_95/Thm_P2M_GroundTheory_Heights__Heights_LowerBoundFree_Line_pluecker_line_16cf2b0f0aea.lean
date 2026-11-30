-- Prove2me | Theorems.hex_69.hex_95.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_pluecker_line_16cf2b0f0aea
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_pluecker_line_16cf2b0f0aea
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T08:41:06.823195+00:00
-- url     : https://prove2.me/theorems/6995a292-b047-5ab8-b3bd-a8fea9ebbe08
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Line pluecker line 16cf2b0f0aea: P2 M Ground Theory Heights  Heights Lower Bound Free Line pluecker line 16cf2b0f0aea
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Line pluecker line 16cf2b0f0aea construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Line pluecker line 16cf2b0f0aea property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/FrameDefinitions/FlagLine.lean#L94-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/FrameDefinitions/FlagLine.lean#L94-L109

import Mathlib
import Definitions.hex_17.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_HasCoverByOne
import Definitions.hex_b6.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_FlagLine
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.LowerBoundFree.Line
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
variable (II : IntersectionSystem)
  (hII : ∀ W : Ideal (MRing (PBlk 2)), IsArithVar W 1 → 0 ≤ II Unit (PBlk 2) W 1 ![fsLine 2])

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_pluecker_line_16cf2b0f0aea (q : Unit × Fin ((lineData II hII).N - 1)) (m : Fin 2) :
    (linePl II hII).pluecker q.1 q.2 m = (linePl II hII).gvar () (0 : Fin 2) m := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«Line».«pluecker_line» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_pluecker_line_16cf2b0f0aea

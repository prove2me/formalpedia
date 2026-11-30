-- Prove2me | Theorems.hex_52.hex_4c.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_BlockAltUnique_card_high_e87bf077c9cb
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_BlockAltUnique_card_high_e87bf077c9cb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T12:02:27.824849+00:00
-- url     : https://prove2.me/theorems/524cd503-bccb-5eb3-a7a4-e328e984ffee
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Block Alt Unique card high e87bf077c9cb: P2 M Ground Theory Heights  Heights Lower Bound Free Block Alt Unique card high e87bf077c9cb
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Block Alt Unique card high e87bf077c9cb construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Block Alt Unique card high e87bf077c9cb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PBlockAltUnique.lean#L101-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PBlockAltUnique.lean#L101-L104

import Mathlib
import Definitions.hex_d5.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagIntProjection
import Definitions.hex_67.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PBlockAltUnique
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
open MvPolynomial Equiv
open GroundTheory.Heights₂.Heights.LowerBoundFree.BlockAltUnique
variable (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ)
omit [Fintype Ψ] [DecidableEq Ψ]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_BlockAltUnique_card_high_e87bf077c9cb (hj : j ≤ N) : (Finset.univ.filter fun i : Fin N => ¬ (i : ℕ) < j).card = N - j := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«BlockAltUnique».«card_high» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_BlockAltUnique_card_high_e87bf077c9cb

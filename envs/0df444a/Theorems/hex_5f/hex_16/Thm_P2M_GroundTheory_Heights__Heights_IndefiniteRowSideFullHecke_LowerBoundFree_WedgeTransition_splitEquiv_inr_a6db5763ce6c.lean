-- Prove2me | Theorems.hex_5f.hex_16.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_WedgeTransition_splitEquiv_inr_a6db5763ce6c
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_WedgeTransition_splitEquiv_inr_a6db5763ce6c
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:37:18.008272+00:00
-- url     : https://prove2.me/theorems/5f163726-ea26-5d15-9842-24c8ee0cadd0
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Lower Bound Free Wedge Transition split Equiv inr a6db5763ce6c: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Lo
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Lower Bound Free Wedge Transition split Equiv inr a6db5763ce6c construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Lower Bound Free Wedge Transition split Equiv inr a6db5763ce6c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PWedgeTransition.lean#L43-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PWedgeTransition.lean#L43-L44

import Mathlib
import Definitions.hex_9d.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsMuModelChartUnit
import Definitions.hex_c8.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PWedgeTransition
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree
open GroundTheory.Heights₂.Heights.LowerBoundFree Submodule Module
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree.WedgeTransition

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_WedgeTransition_splitEquiv_inr_a6db5763ce6c {j N : ℕ} (hj : j ≤ N) (a : Fin (N - j)) : splitEquiv hj (Sum.inr a) = tailIdx hj a := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«LowerBoundFree».«WedgeTransition».«splitEquiv_inr» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_WedgeTransition_splitEquiv_inr_a6db5763ce6c

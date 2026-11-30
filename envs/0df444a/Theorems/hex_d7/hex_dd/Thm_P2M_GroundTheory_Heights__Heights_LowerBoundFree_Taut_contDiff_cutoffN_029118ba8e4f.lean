-- Prove2me | Theorems.hex_d7.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_Taut_contDiff_cutoffN_029118ba8e4f
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_Taut_contDiff_cutoffN_029118ba8e4f
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:51:44.919107+00:00
-- url     : https://prove2.me/theorems/d7dd0bb4-613f-493a-9ebe-fce4baa0b11a
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Taut cont Diff cutoff N 029118ba8e4f: P2 M Ground Theory Heights  Heights Lower Bound Free Taut cont Diff cutoff N 029118ba8e4f
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Taut cont Diff cutoff N 029118ba8e4f construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Taut cont Diff cutoff N 029118ba8e4f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/Counterexample/OscWeight.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/Counterexample/OscWeight.lean#L14-L16

import Mathlib
import Definitions.hex_b9.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_Counterexample_OscWeight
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.LowerBoundFree.Taut

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_Taut_contDiff_cutoffN_029118ba8e4f : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun u : ℂ => cutoff (‖u‖ ^ 2) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«Taut».«contDiff_cutoffN» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_Taut_contDiff_cutoffN_029118ba8e4f

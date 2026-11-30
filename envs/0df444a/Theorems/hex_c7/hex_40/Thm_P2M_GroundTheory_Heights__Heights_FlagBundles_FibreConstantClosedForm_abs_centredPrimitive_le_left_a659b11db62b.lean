-- Prove2me | Theorems.hex_c7.hex_40.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_abs_centredPrimitive_le_left_a659b11db62b
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_abs_centredPrimitive_le_left_a659b11db62b
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:15:47.725196+00:00
-- url     : https://prove2.me/theorems/c740c7df-0840-5494-87fb-e9c60201dc2d
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles Fibre Constant Closed Form abs centred Primitive le left a659b11db62b: P2 M Ground Theory Heights  Heights Flag Bundles Fibre Constant Closed Form abs
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles Fibre Constant Closed Form abs centred Primitive le left a659b11db62b construction uses the P2 M Ground Theory Heights  Heights Flag Bundles Fibre Constant Closed Form abs centred Primitive le left a659b11db62b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PFibreConstantClosedForm.lean#L180-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PFibreConstantClosedForm.lean#L180-L188

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_8f.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PFibreConstantClosedForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open MvPolynomial MeasureTheory Finset
open scoped InnerProductSpace
noncomputable section
open GroundTheory.Heights₂.Heights.FlagBundles.FibreConstantClosedForm

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_abs_centredPrimitive_le_left_a659b11db62b (a : ℕ) {c : ℝ} (hc : c ∈ Set.Icc (-1 : ℝ) 1) :
    |centredPrimitive (Polynomial.X ^ a) c| ≤ 2 * (c + 1) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«FibreConstantClosedForm».«abs_centredPrimitive_le_left» := P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_abs_centredPrimitive_le_left_a659b11db62b

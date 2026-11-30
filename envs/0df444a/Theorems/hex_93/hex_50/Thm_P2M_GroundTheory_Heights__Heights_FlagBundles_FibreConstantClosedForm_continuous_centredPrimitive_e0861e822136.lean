-- Prove2me | Theorems.hex_93.hex_50.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_continuous_centredPrimitive_e0861e822136
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_continuous_centredPrimitive_e0861e822136
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:15:50.277302+00:00
-- url     : https://prove2.me/theorems/93500301-6254-5a92-a9d9-7e26bf81663f
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles Fibre Constant Closed Form continuous centred Primitive e0861e822136: P2 M Ground Theory Heights  Heights Flag Bundles Fibre Constant Closed Form conti
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles Fibre Constant Closed Form continuous centred Primitive e0861e822136 construction uses the P2 M Ground Theory Heights  Heights Flag Bundles Fibre Constant Closed Form continuous centred Primitive e0861e822136 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PFibreConstantClosedForm.lean#L211-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PFibreConstantClosedForm.lean#L211-L218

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

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_continuous_centredPrimitive_e0861e822136 (a : ℕ) : Continuous (centredPrimitive (Polynomial.X ^ a)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«FibreConstantClosedForm».«continuous_centredPrimitive» := P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_continuous_centredPrimitive_e0861e822136

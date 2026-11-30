-- Prove2me | Theorems.hex_75.hex_85.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_centredPrimitive_X_pow_b89d839deb5f
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_centredPrimitive_X_pow_b89d839deb5f
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T05:29:02.574028+00:00
-- url     : https://prove2.me/theorems/758532c6-147d-44d4-bdd8-35c28b330926
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles Fibre Constant Closed Form centred Primitive X pow b89d839deb5f: P2 M Ground Theory Heights  Heights Flag Bundles Fibre Constant Closed Form centred Pr
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles Fibre Constant Closed Form centred Primitive X pow b89d839deb5f construction uses the P2 M Ground Theory Heights  Heights Flag Bundles Fibre Constant Closed Form centred Primitive X pow b89d839deb5f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PFibreConstantClosedForm.lean#L30-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PFibreConstantClosedForm.lean#L30-L33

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

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_centredPrimitive_X_pow_b89d839deb5f (a : ℕ) (c : ℝ) :
    centredPrimitive (Polynomial.X ^ a) c =
      ∫ t in (-1 : ℝ)..c, (t ^ a - uniformMean (fun t : ℝ => t ^ a)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«FibreConstantClosedForm».«centredPrimitive_X_pow» := P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_centredPrimitive_X_pow_b89d839deb5f

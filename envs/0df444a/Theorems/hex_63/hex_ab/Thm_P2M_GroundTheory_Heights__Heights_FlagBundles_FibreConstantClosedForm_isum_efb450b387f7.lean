-- Prove2me | Theorems.hex_63.hex_ab.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_isum_efb450b387f7
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_isum_efb450b387f7
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T05:08:42.228968+00:00
-- url     : https://prove2.me/theorems/63aba4c8-f48d-4573-adc5-a7f4691d7abb
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles Fibre Constant Closed Form isum efb450b387f7: P2 M Ground Theory Heights  Heights Flag Bundles Fibre Constant Closed Form isum efb450b387f7
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles Fibre Constant Closed Form isum efb450b387f7 construction uses the P2 M Ground Theory Heights  Heights Flag Bundles Fibre Constant Closed Form isum efb450b387f7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PFibreConstantClosedForm.lean#L89-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PFibreConstantClosedForm.lean#L89-L91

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

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_isum_efb450b387f7 {ι : Type*} (a b : ℝ) (s : Finset ι) (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«FibreConstantClosedForm».«isum» := P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_isum_efb450b387f7

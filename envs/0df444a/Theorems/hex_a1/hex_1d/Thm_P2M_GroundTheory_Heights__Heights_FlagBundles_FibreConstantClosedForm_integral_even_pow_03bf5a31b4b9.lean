-- Prove2me | Theorems.hex_a1.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_integral_even_pow_03bf5a31b4b9
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_integral_even_pow_03bf5a31b4b9
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:15:51.921152+00:00
-- url     : https://prove2.me/theorems/a11d63de-3695-542e-a790-a3bfd2935a8f
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles Fibre Constant Closed Form integral even pow 03bf5a31b4b9: P2 M Ground Theory Heights  Heights Flag Bundles Fibre Constant Closed Form integral even po
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles Fibre Constant Closed Form integral even pow 03bf5a31b4b9 construction uses the P2 M Ground Theory Heights  Heights Flag Bundles Fibre Constant Closed Form integral even pow 03bf5a31b4b9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PFibreConstantClosedForm.lean#L267-L272
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PFibreConstantClosedForm.lean#L267-L272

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

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_integral_even_pow_03bf5a31b4b9 (j : ℕ) : ∫ c in (-1 : ℝ)..1, c ^ (2 * j) = 2 / (2 * j + 1) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«FibreConstantClosedForm».«integral_even_pow» := P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_integral_even_pow_03bf5a31b4b9

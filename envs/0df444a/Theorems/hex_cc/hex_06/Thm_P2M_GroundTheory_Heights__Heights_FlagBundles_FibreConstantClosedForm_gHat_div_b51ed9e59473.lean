-- Prove2me | Theorems.hex_cc.hex_06.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_gHat_div_b51ed9e59473
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_gHat_div_b51ed9e59473
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:15:53.683135+00:00
-- url     : https://prove2.me/theorems/cc06696b-d695-58c8-9a3f-11c0fa9ba06d
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles Fibre Constant Closed Form g Hat div b51ed9e59473: P2 M Ground Theory Heights  Heights Flag Bundles Fibre Constant Closed Form g Hat div b51ed9e59473
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles Fibre Constant Closed Form g Hat div b51ed9e59473 construction uses the P2 M Ground Theory Heights  Heights Flag Bundles Fibre Constant Closed Form g Hat div b51ed9e59473 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PFibreConstantClosedForm.lean#L254-L265
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PFibreConstantClosedForm.lean#L254-L265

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

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_gHat_div_b51ed9e59473 (k : ℕ) (c : ℝ) :
    ((1 - c ^ (2 * k)) - k * (1 - c ^ 2)) / (1 - c ^ 2) =
      ∑ j ∈ Finset.range k, c ^ (2 * j) - k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«FibreConstantClosedForm».«gHat_div» := P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_gHat_div_b51ed9e59473

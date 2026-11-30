-- Prove2me | Theorems.hex_84.hex_1e.Thm_ReciprocityTheory_L2DbarEstimates_I_vanish_div
-- name    : ReciprocityTheory.L2DbarEstimates.I.vanish_div
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T10:57:59.371338+00:00
-- url     : https://prove2.me/theorems/841e41ea-6e3a-4d5a-aa59-0d908ddd7903
-- title:
--   I: vanish div
-- statement:
--   The I construction uses the vanish div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/LeviForms/Vanish.lean#L29-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/LeviForms/Vanish.lean#L29-L71

import Definitions.hex_e4.hex_bb.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_BergmanExistsStatement
import Definitions.hex_52.hex_03.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_Vanish
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.I
open MeasureTheory Metric Filter Topology
open scoped ENNReal

theorem ReciprocityTheory.L2DbarEstimates.I.vanish_div (n : ℕ) (hn : 1 ≤ n) (hDiv : C.MVDivStatement) {ρ c : ℝ} (hρ : 0 < ρ)
    (hc : 0 < c) {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝[>] 0)) :
    Tendsto (fun k => ∫⁻ y in ball (0 : V n) ρ,
      ENNReal.ofReal ((c * ‖y‖ ^ 2 + δ k) ^ (-(n : ℝ)))) atTop (𝓝 ∞) := by sorry

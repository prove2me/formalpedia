-- Prove2me | Theorems.hex_8d.hex_a4.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_MG_coeffs_of_small
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.MG.coeffs_of_small
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T23:57:13.746684+00:00
-- url     : https://prove2.me/theorems/8da4aabd-900f-4a16-b525-acae27b8de67
-- title:
--   MG: coeffs of small
-- statement:
--   The MG construction uses the coeffs of small property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/ModelGamA.lean#L70-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/ModelGamA.lean#L70-L102

import Mathlib
import Definitions.hex_bd.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ModelGamA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.PullbackSections.MG
open Matrix
variable {r : ℕ}

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.MG.coeffs_of_small (a b c : ℂ) (δ : ℝ) (hδ : 0 < δ)
    (h : ∀ s : ℂ, ‖s‖ < δ → a + s * b - s ^ 2 * c = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by sorry

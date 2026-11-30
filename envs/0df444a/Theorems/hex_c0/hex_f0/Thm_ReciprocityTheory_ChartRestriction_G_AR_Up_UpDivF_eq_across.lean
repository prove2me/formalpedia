-- Prove2me | Theorems.hex_c0.hex_f0.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_UpDivF_eq_across
-- name    : ReciprocityTheory.ChartRestriction.G.AR.Up.UpDivF.eq_across
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:03:19.183045+00:00
-- url     : https://prove2.me/theorems/c0f01de8-2b42-5e7f-9352-13c4dfb5e36a
-- title:
--   Up Div F: eq across
-- statement:
--   The Up Div F construction uses the eq across property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovVolumes/UpperBounds/UpDivStatementPfF.lean#L239-L254
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovVolumes/UpperBounds/UpDivStatementPfF.lean#L239-L254

import Definitions.hex_a1.hex_82.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_UpDivStatementPfC
import Definitions.hex_04.hex_82.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_UpDivStatementPfF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up
open ReciprocityTheory.ChartRestriction.G.AR.Up.UpDivF
open ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Metric Set Filter
open scoped ENNReal
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.G.AR.Up.UpDivF.eq_across {U : Set (V n)} (hU : IsOpen U) (hUc : IsPreconnected U) {g : V n → ℂ}
    (hg : DifferentiableOn ℂ g U) (hg0 : ∃ z ∈ U, g z ≠ 0) {f : V n → ℂ} (hf : ContinuousOn f U)
    (h0 : ∀ z ∈ U, g z ≠ 0 → f z = 0) : ∀ z ∈ U, f z = 0 := by sorry

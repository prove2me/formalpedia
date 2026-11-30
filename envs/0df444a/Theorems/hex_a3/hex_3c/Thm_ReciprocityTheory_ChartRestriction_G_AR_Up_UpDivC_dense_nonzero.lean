-- Prove2me | Theorems.hex_a3.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_UpDivC_dense_nonzero
-- name    : ReciprocityTheory.ChartRestriction.G.AR.Up.UpDivC.dense_nonzero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:03:02.051961+00:00
-- url     : https://prove2.me/theorems/a33c1be7-b4b6-5d13-baf2-0520c0bff925
-- title:
--   Up Div C: dense nonzero
-- statement:
--   The Up Div C construction uses the dense nonzero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovVolumes/UpperBounds/UpDivStatementPfC.lean#L13-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovVolumes/UpperBounds/UpDivStatementPfC.lean#L13-L34

import Definitions.hex_03.hex_13.Def_ReciprocityTheory_L2DbarEstimates_WeakHolomorphy_ExtNull
import Definitions.hex_4f.hex_a9.Def_ReciprocityTheory_L2DbarEstimates_WeakHolomorphy_ImportsAlt
import Definitions.hex_ae.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_UpDivStatementPfB
import Definitions.hex_a1.hex_82.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_UpDivStatementPfC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up
open ReciprocityTheory.ChartRestriction.G.AR.Up.UpDivC
open ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Metric Set Filter
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.G.AR.Up.UpDivC.dense_nonzero {U : Set (V n)} (hU : IsOpen U) (hUc : IsPreconnected U) {g : V n → ℂ}
    (hg : DifferentiableOn ℂ g U) (hg0 : ∃ z ∈ U, g z ≠ 0) {z : V n} (hz : z ∈ U) :
    ∃ᶠ y in 𝓝 z, y ∈ U ∧ g y ≠ 0 := by sorry

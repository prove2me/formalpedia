-- Prove2me | Theorems.hex_c6.hex_74.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_wgt_smooth
-- name    : ReciprocityTheory.ChartRestriction.G.AR.Up.HE.wgt_smooth
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:06:17.25458+00:00
-- url     : https://prove2.me/theorems/c674cc4f-f7ae-5678-831c-8964aacbaf94
-- title:
--   HE: wgt smooth
-- statement:
--   The HE construction uses the wgt smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovVolumes/UpperBounds/InterpStatementPfG.lean#L46-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovVolumes/UpperBounds/InterpStatementPfG.lean#L46-L55

import Definitions.hex_9d.hex_bd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfF
import Definitions.hex_88.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.HE
open ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Metric Filter Complex
open scoped ContDiff ComplexConjugate
noncomputable section
variable {n : ℕ} {U : Set (V n)}

theorem ReciprocityTheory.ChartRestriction.G.AR.Up.HE.wgt_smooth (hU : IsOpen U) {ψ : V n → ℝ} (hψ : ContDiffOn ℝ ∞ ψ U) {s : Fin n → V n → ℂ}
    (hs : ∀ k, DifferentiableOn ℂ (s k) U) (k0 : Fin n) :
    ContDiffOn ℝ ∞ (wgt ψ s) {y | y ∈ U ∧ s k0 y ≠ 0} := by sorry

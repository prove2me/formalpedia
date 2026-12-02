-- Prove2me | Theorems.hex_d2.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_ptwise
-- name    : ReciprocityTheory.ChartRestriction.G.I2.Col.ptwise
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T12:06:21.052296+00:00
-- url     : https://prove2.me/theorems/d246727f-f719-5dce-b6b2-cf57b322705a
-- title:
--   Col: ptwise
-- statement:
--   The Col construction uses the ptwise property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/ContinuousPointNormSqQuotient.lean#L182-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/ContinuousPointNormSqQuotient.lean#L182-L240

import Definitions.hex_63.hex_71.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ThresholdGeDimension
import Definitions.hex_d4.hex_b9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ContinuousPointNormSqQuotient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open Complex NumberField MeasureTheory
open scoped InnerProductSpace ENNReal Pointwise
noncomputable section
open ReciprocityTheory.ChartRestriction.G.I2.Col
variable {E : Type} [Field E] [NumberField E]
variable {X : PT E} {I : Submodule ℤ (Vsp X.dim)} {DF : ℕ} {P : Par X DF} (hI : IsSplit P I)
  (hP : Ext.PackingCount) (hA : Ext.GaussianTailBound) {β : EuclideanSpace ℂ (Fin (gB (IR I))) → ℂ}
  (hβ : β ∈ (YB hI hP P.q).Sec P.q) {B : ℝ} (hB0 : 0 ≤ B)
  (hB : ∀ t, ‖β t‖ ^ 2 * Real.exp (-(P.q * Real.pi) * ‖t‖ ^ 2) ≤ B ^ 2)
include hI hP hA hβ hB0 hB

theorem ReciprocityTheory.ChartRestriction.G.I2.Col.ptwise (x : Vsp X.dim) :
    ENNReal.ofReal (‖sP X I P.q β x‖ ^ 2 * Real.exp (-(P.q * Real.pi) * ‖x‖ ^ 2)) ≤ 2 * PhiE hI hP β x := by sorry

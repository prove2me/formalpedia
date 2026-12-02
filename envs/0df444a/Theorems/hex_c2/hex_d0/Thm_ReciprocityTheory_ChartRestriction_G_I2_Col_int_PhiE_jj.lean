-- Prove2me | Theorems.hex_c2.hex_d0.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_int_PhiE_jj
-- name    : ReciprocityTheory.ChartRestriction.G.I2.Col.int_PhiE_jj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T12:06:29.084469+00:00
-- url     : https://prove2.me/theorems/c2d08e96-0cd7-5357-9942-016dc95d9a46
-- title:
--   Col: int Phi E jj
-- statement:
--   The Col construction uses the int Phi E jj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/ContinuousPointNormSqQuotient.lean#L118-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/ContinuousPointNormSqQuotient.lean#L118-L145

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
  (hP : Ext.PackingCount) (β : EuclideanSpace ℂ (Fin (gB (IR I))) → ℂ)
variable {β} (hβ : β ∈ (YB hI hP P.q).Sec P.q)
include hβ

theorem ReciprocityTheory.ChartRestriction.G.I2.Col.int_PhiE_jj (v : Vsp X.dim) :
    ∫⁻ t in ZSpan.fundamentalDomain (YB hI hP P.q).b, PhiE hI hP β (v + jj (IR I) t) =
      AE X I P.q v * ∫⁻ t in ZSpan.fundamentalDomain (YB hI hP P.q).b,
        ENNReal.ofReal ((YB hI hP P.q).ptN2 P.q β t) := by sorry

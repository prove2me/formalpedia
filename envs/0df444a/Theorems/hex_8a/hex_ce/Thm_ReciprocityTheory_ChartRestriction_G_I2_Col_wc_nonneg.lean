-- Prove2me | Theorems.hex_8a.hex_ce.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_wc_nonneg
-- name    : ReciprocityTheory.ChartRestriction.G.I2.Col.wc_nonneg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T12:06:20.789017+00:00
-- url     : https://prove2.me/theorems/8acef6cd-ec7a-5ec0-9204-6eb11bc314a0
-- title:
--   Col: wc nonneg
-- statement:
--   The Col construction uses the wc nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/ContinuousPointNormSqQuotient.lean#L103-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/ContinuousPointNormSqQuotient.lean#L103-L103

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
omit hβ

theorem ReciprocityTheory.ChartRestriction.G.I2.Col.wc_nonneg (c : Qc X I) (v : Vsp X.dim) : 0 ≤ wc X I P.q c v := by sorry

-- Prove2me | Theorems.hex_b8.hex_e2.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_cont_uc
-- name    : ReciprocityTheory.ChartRestriction.G.I2.Col.cont_uc
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T12:06:28.634149+00:00
-- url     : https://prove2.me/theorems/b8e23039-a99a-56f0-8760-f29b030fb069
-- title:
--   Col: cont uc
-- statement:
--   The Col construction uses the cont uc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/ContinuousPointNormSqQuotient.lean#L14-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/ContinuousPointNormSqQuotient.lean#L14-L20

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

theorem ReciprocityTheory.ChartRestriction.G.I2.Col.cont_uc {ι : Type} [Fintype ι] (K : Submodule ℝ (EuclideanSpace ℂ ι)) : Continuous (uc K) := by sorry

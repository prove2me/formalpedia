-- Prove2me | Theorems.hex_7d.hex_93.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_Uh_add
-- name    : ReciprocityTheory.ChartRestriction.G.I2.Col.Uh_add
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T11:05:09.375962+00:00
-- url     : https://prove2.me/theorems/7d93db7a-19cc-55bf-934c-ee356fa5118a
-- title:
--   Col: Uh add
-- statement:
--   The Col construction uses the Uh add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/TranslationZeroModeLift.lean#L24-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/TranslationZeroModeLift.lean#L24-L70

import Definitions.hex_8a.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_QuotientTorusMinimumBound
import Definitions.hex_71.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TranslationZeroModeLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open Complex NumberField
open scoped InnerProductSpace
noncomputable section
open ReciprocityTheory.ChartRestriction.G.I2.Col
variable {E : Type} [Field E] [NumberField E]

theorem ReciprocityTheory.ChartRestriction.G.I2.Col.Uh_add (X : PT E) (q : ℕ) {a b : Vsp X.dim} (ha : a ∈ X.L) (hb : b ∈ X.L) (F : Vsp X.dim → ℂ) :
    Uh X q a (Uh X q b F) = Uh X q (a + b) F := by sorry

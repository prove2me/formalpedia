-- Prove2me | Theorems.hex_80.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_YB_ka
-- name    : ReciprocityTheory.ChartRestriction.G.I2.Col.YB_ka
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T10:37:38.662297+00:00
-- url     : https://prove2.me/theorems/808e3daf-254a-54e0-8ea5-e89b52573f34
-- title:
--   Col: YB ka
-- statement:
--   The Col construction uses the YB ka property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/QuotientTorusMinimumBound.lean#L267-L267
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/QuotientTorusMinimumBound.lean#L267-L267

import Definitions.hex_d9.hex_6c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_MemOfProjTwoEqZero
import Definitions.hex_3e.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_PropASt
import Definitions.hex_8a.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_QuotientTorusMinimumBound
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
variable {X : PT E} {I : Submodule ℤ (Vsp X.dim)} {DF : ℕ} {P : Par X DF} (hI : IsSplit P I)
include hI
variable (hP : Ext.PackingCount)

theorem ReciprocityTheory.ChartRestriction.G.I2.Col.YB_ka (q : ℕ) {x : Vsp X.dim} (hx : x ∈ Ip X I) : (YB hI hP q).ka (wmap (IR I) x) = (X.eps x : ℂ) ^ q := by sorry

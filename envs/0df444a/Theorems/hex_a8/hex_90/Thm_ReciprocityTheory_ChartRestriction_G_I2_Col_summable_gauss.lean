-- Prove2me | Theorems.hex_a8.hex_90.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_summable_gauss
-- name    : ReciprocityTheory.ChartRestriction.G.I2.Col.summable_gauss
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T11:36:29.078163+00:00
-- url     : https://prove2.me/theorems/a890deaa-1ba4-55e7-a959-68f5e3738e65
-- title:
--   Col: summable gauss
-- statement:
--   The Col construction uses the summable gauss property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/DifferentiableZeroModeLiftOf.lean#L98-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/DifferentiableZeroModeLiftOf.lean#L98-L100

import Definitions.hex_8d.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_UQEqZero
import Definitions.hex_cc.hex_04.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_PropAC
import Definitions.hex_f6.hex_e3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_DifferentiableZeroModeLiftOf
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
  (q : ℕ) (β : EuclideanSpace ℂ (Fin (gB (IR I))) → ℂ)
include hI

theorem ReciprocityTheory.ChartRestriction.G.I2.Col.summable_gauss (hP : Ext.PackingCount) (hA : Ext.GaussianTailBound) (a : ℝ) (ha : 1 / 2 ≤ a) :
    Summable (fun c : Qc X I => Real.exp (-(a * P.q) * ‖uQ X I c‖ ^ 2)) := by sorry

-- Prove2me | Theorems.hex_4f.hex_c6.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_exp_shift_le
-- name    : ReciprocityTheory.ChartRestriction.G.I2.Col.exp_shift_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T11:36:28.578146+00:00
-- url     : https://prove2.me/theorems/4fc6aefe-4dfa-59a6-8d6d-9ed52e158f90
-- title:
--   Col: exp shift le
-- statement:
--   The Col construction uses the exp shift le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/DifferentiableZeroModeLiftOf.lean#L68-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/DifferentiableZeroModeLiftOf.lean#L68-L77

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

theorem ReciprocityTheory.ChartRestriction.G.I2.Col.exp_shift_le (a : ℝ) (ha : 0 ≤ a) (u w : Vsp X.dim) :
    Real.exp (-a * ‖u - w‖ ^ 2) ≤ Real.exp (a * ‖u‖ ^ 2) * Real.exp (-(a / 2) * ‖w‖ ^ 2) := by sorry

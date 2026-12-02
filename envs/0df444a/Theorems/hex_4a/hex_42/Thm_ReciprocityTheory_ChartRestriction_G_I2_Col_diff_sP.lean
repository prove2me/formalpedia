-- Prove2me | Theorems.hex_4a.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_diff_sP
-- name    : ReciprocityTheory.ChartRestriction.G.I2.Col.diff_sP
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T11:36:28.180217+00:00
-- url     : https://prove2.me/theorems/4a42f6f3-23dc-5564-b6b6-f7f005cfe1d9
-- title:
--   Col: diff s P
-- statement:
--   The Col construction uses the diff s P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/DifferentiableZeroModeLiftOf.lean#L192-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/DifferentiableZeroModeLiftOf.lean#L192-L201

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
  {β : EuclideanSpace ℂ (Fin (gB (IR I))) → ℂ} (hP : Ext.PackingCount) (hA : Ext.GaussianTailBound)
  {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ t, ‖β t‖ ^ 2 * Real.exp (-(P.q * Real.pi) * ‖t‖ ^ 2) ≤ B ^ 2)
include hI hP hA hB0 hB

theorem ReciprocityTheory.ChartRestriction.G.I2.Col.diff_sP (hβd : Differentiable ℂ β) : Differentiable ℂ (sP X I P.q β) := by sorry

-- Prove2me | Theorems.hex_d4.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_diff_Tm
-- name    : ReciprocityTheory.ChartRestriction.G.I2.Col.diff_Tm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T11:36:27.976466+00:00
-- url     : https://prove2.me/theorems/d44954a8-c6fa-5b36-bd46-86e6eaca90f9
-- title:
--   Col: diff Tm
-- statement:
--   The Col construction uses the diff Tm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/DifferentiableZeroModeLiftOf.lean#L156-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/DifferentiableZeroModeLiftOf.lean#L156-L162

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
variable {q β}
omit hI

theorem ReciprocityTheory.ChartRestriction.G.I2.Col.diff_Tm (hβd : Differentiable ℂ β) (γ : Vsp X.dim) : Differentiable ℂ (Uh X q γ (F0 I q β)) := by sorry

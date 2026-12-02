-- Prove2me | Theorems.hex_9e.hex_60.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_norm_Tm
-- name    : ReciprocityTheory.ChartRestriction.G.I2.Col.norm_Tm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T11:36:28.980099+00:00
-- url     : https://prove2.me/theorems/9e60c943-033d-5682-8851-b9492b7f10a4
-- title:
--   Col: norm Tm
-- statement:
--   The Col construction uses the norm Tm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/DifferentiableZeroModeLiftOf.lean#L41-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/DifferentiableZeroModeLiftOf.lean#L41-L66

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

theorem ReciprocityTheory.ChartRestriction.G.I2.Col.norm_Tm (γ : X.L) (v : Vsp X.dim) :
    ‖Tm X I q β γ v‖ = Real.exp (q * Real.pi * ‖v‖ ^ 2 / 2) *
      Real.exp (-(q * Real.pi) * ‖uc (IR I) (v - γ)‖ ^ 2) *
        (‖β (wmap (IR I) (v - γ))‖ * Real.exp (-(q * Real.pi) * ‖wmap (IR I) (v - γ)‖ ^ 2 / 2)) := by sorry

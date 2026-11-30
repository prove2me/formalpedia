-- Prove2me | Theorems.hex_71.hex_fa.Thm_GlobalTheory_Ex_UnitNorm_twist_int
-- name    : GlobalTheory.Ex.UnitNorm.twist_int
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:06:31.249603+00:00
-- url     : https://prove2.me/theorems/71fa0848-fd81-5b25-8377-1647e5d60008
-- title:
--   Unit Norm: twist int
-- statement:
--   The Unit Norm construction uses the twist int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/NormValFUnit.lean#L241-L264
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/NormValFUnit.lean#L241-L264

import Mathlib
import Definitions.hex_fb.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CharZeroOfIsPrimitiveRoot
import Definitions.hex_8b.hex_56.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ArcVarZpowInjective
import Definitions.hex_1b.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NormValFUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.UnitNorm
variable {C : Type} [NormedField C]
variable (N : NumD C) (hθ : ∀ x y u, N.θ x y u ∈ oneU C) (hσ : ∀ x, N.σ x ∈ oneU C) (hψ : ∀ χ, N.ψ χ ∈ oneU C)
include hθ
include hσ
include hψ

theorem GlobalTheory.Ex.UnitNorm.twist_int (hth : ∀ x, ‖N.th x‖ ≤ 1) {k : ℕ} (β : N.Form k) (u : Cˣ) (hu : ‖(u : C)‖ < 1) :
    ∃ q : QuadraticMap ℤ N.X ℝ, (N.twist β u).Int q ∧ ∀ y, q y = -Real.log ‖(u : C)‖ * (β.be y y / 2) := by sorry

-- Prove2me | Theorems.hex_80.hex_12.Thm_GlobalTheory_LBObs_Model_lift_of_isObU_zero
-- name    : GlobalTheory.LBObs.Model.lift_of_isObU_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:10:11.334882+00:00
-- url     : https://prove2.me/theorems/8012df74-dae9-586a-97cf-e75934c2f72f
-- title:
--   Model: lift of is Ob U zero
-- statement:
--   The Model construction uses the lift of is Ob U zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsIsObUNeZero.lean#L70-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsIsObUNeZero.lean#L70-L94

import Mathlib
import Definitions.hex_e5.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasOpens
import Definitions.hex_4b.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsOb1NeZero
import Definitions.hex_55.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsObUNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.LiftSys GlobalTheory.Obs GlobalTheory.Obs.Model
open GlobalTheory GlobalTheory.LBObs GlobalTheory.LBObs.Model
variable {R R₀ : Type} [CommRing R] [CommRing R₀] {I : Ideal R} {π : R →+* R₀} {R₁ : Type} [CommRing R₁] [Algebra R₀ R₁]
variable {C : Type} [Category.{0} C] {F : C ⥤ CommAlgCat.{0} R₀}
variable (hI : I ^ 2 = 0)
include hI

theorem GlobalTheory.LBObs.Model.lift_of_isObU_zero (L : Pre I π F) (α : Aug I π R₁) {u : ∀ (T T' : C) (_ : T ⟶ T'), (F.obj T')ˣ}
    (h : IsObU L α u 0) : ∃ v : ∀ (T T' : C) (_ : T ⟶ T'), L.B T', (∀ T T' a, L.p T' (v T T' a) = (u T T' a : F.obj T')) ∧
      ∀ (T T' T'' : C) (a : T ⟶ T') (b : T' ⟶ T''), L.ρ b (v T T' a) * v T' T'' b = v T T'' (a ≫ b) := by sorry

-- Prove2me | Theorems.hex_b3.hex_3a.Thm_GlobalTheory_RigChart_Model_isConstAlong_per_iff
-- name    : GlobalTheory.RigChart.Model.isConstAlong_per_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T21:45:07.040146+00:00
-- url     : https://prove2.me/theorems/b33a3848-b816-5d13-88ed-be23d8a1c7c1
-- title:
--   Model: is Const Along per iff
-- statement:
--   The Model construction uses the is Const Along per iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotIsConstAlongConeZero.lean#L200-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotIsConstAlongConeZero.lean#L200-L212

import Mathlib
import Definitions.hex_2d.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RigidForFan
import Definitions.hex_51.hex_94.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_PsiWeightZeroLinearCombination
import Definitions.hex_1f.hex_65.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotIsConstAlongConeZero
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open ReciprocityTheory.ChartRestriction.G.Out.InhTate
open GlobalTheory.Toroidal GlobalTheory.ToricData
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.RigChart GlobalTheory.RigChart.Model
variable {R : Type} [CommRing R] [IsDomain R] {X : Type} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (q : X → (FractionRing R)ˣ) {m : ℕ} (t : Fin m → R) (gam : Fin m → LinearMap.BilinForm ℤ X)

theorem GlobalTheory.RigChart.Model.isConstAlong_per_iff (v : Aˣ) (b : ℤ × ℤ → ℤ) {k : Type} [Field k] (ρ : A →+* DualNumber k) (a : Fin 1 → k) :
    IsConstAlong (toricPre A (ℤ × ℤ) (per v b)) ![tt] ![frm] ρ a ↔ ∀ y z : ℤ × ℤ,
      ρ (v ^ (b (y + z) - b y - b z) : Aˣ) = ((1 : DualNumber k) + (TrivSqZeroExt.inr (a 0 * frm y z) : DualNumber k)) *
        constHom ρ (v ^ (b (y + z) - b y - b z) : Aˣ) := by sorry

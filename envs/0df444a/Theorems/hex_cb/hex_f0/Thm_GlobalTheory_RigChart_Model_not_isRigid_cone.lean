-- Prove2me | Theorems.hex_cb.hex_f0.Thm_GlobalTheory_RigChart_Model_not_isRigid_cone
-- name    : GlobalTheory.RigChart.Model.not_isRigid_cone
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:45:13.801692+00:00
-- url     : https://prove2.me/theorems/cbf0b393-8c25-53b9-8829-3fddaf52d76a
-- title:
--   Model: not is Rigid cone
-- statement:
--   The Model construction uses the not is Rigid cone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotIsConstAlongConeZero.lean#L289-L294
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotIsConstAlongConeZero.lean#L289-L294

import Mathlib
import Definitions.hex_2d.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RigidForFan
import Definitions.hex_51.hex_94.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_PsiWeightZeroLinearCombination
import Definitions.hex_1f.hex_65.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotIsConstAlongConeZero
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

theorem GlobalTheory.RigChart.Model.not_isRigid_cone : ¬ IsRigid (toricPre A (ℤ × ℤ) (per vs fun y => nrm y)) ![tt] ![frm] := by sorry

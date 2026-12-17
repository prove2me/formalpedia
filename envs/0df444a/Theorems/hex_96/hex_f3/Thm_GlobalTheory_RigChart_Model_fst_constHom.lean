-- Prove2me | Theorems.hex_96.hex_f3.Thm_GlobalTheory_RigChart_Model_fst_constHom
-- name    : GlobalTheory.RigChart.Model.fst_constHom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:37:19.752682+00:00
-- url     : https://prove2.me/theorems/96f39894-6d37-50c3-82e9-caa9fdc80304
-- title:
--   Model: fst const Hom
-- statement:
--   The Model construction uses the fst const Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotIsConstAlongConeZero.lean#L57-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotIsConstAlongConeZero.lean#L57-L61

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

theorem GlobalTheory.RigChart.Model.fst_constHom {R k : Type} [CommRing R] [Field k] (ρ : R →+* DualNumber k) :
    spMap (TrivSqZeroExt.fstHom k k k).toRingHom ≫ spMap ρ =
      spMap (TrivSqZeroExt.fstHom k k k).toRingHom ≫ spMap (constHom ρ) := by sorry

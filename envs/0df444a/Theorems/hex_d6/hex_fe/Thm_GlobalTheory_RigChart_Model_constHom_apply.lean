-- Prove2me | Theorems.hex_d6.hex_fe.Thm_GlobalTheory_RigChart_Model_constHom_apply
-- name    : GlobalTheory.RigChart.Model.constHom_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T21:48:37.592829+00:00
-- url     : https://prove2.me/theorems/d6fe2956-1b28-511d-9c8b-2bfb7a33340c
-- title:
--   Model: const Hom apply
-- statement:
--   The Model construction uses the const Hom apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotIsConstAlongConeZero.lean#L54-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotIsConstAlongConeZero.lean#L54-L55

import Mathlib
import Definitions.hex_2d.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RigidForFan
import Definitions.hex_51.hex_94.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_PsiWeightZeroLinearCombination
import Definitions.hex_1f.hex_65.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotIsConstAlongConeZero
import Theorems.hex_62.hex_2f.Thm_GlobalTheory_FieldBaseChange_constHom_apply
import Theorems.hex_6a.hex_d8.Thm_GlobalTheory_SectionRing_constHom_apply
import Theorems.hex_4a.hex_5f.Thm_GlobalTheory_TorsionZero_constHom_apply
import Theorems.hex_d7.hex_25.Thm_GlobalTheory_ZH_ConeClosed_constHom_apply
import Theorems.hex_fd.hex_10.Thm_GlobalTheory_ZH_ToImm_constHom_apply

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

theorem GlobalTheory.RigChart.Model.constHom_apply {R k : Type} [CommRing R] [Field k] (ρ : R →+* DualNumber k) (r : R) :
    constHom ρ r = TrivSqZeroExt.inl (ρ r).fst := by sorry

-- Prove2me | Theorems.hex_92.hex_08.Thm_GlobalTheory_GlobalAllLevels_above_of_isTransition
-- name    : GlobalTheory.GlobalAllLevels.above_of_isTransition
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T06:03:21.227574+00:00
-- url     : https://prove2.me/theorems/9208022a-d338-51fc-93ff-216db1ef4afd
-- title:
--   Global All Levels: above of is Transition
-- statement:
--   The Global All Levels construction uses the above of is Transition property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsSysGlobalModels.lean#L122-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsSysGlobalModels.lean#L122-L138

import Mathlib
import Definitions.hex_0c.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmHostRootComplexEqPmSqrt
import Definitions.hex_10.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ModelDominatedOfMapToBaseModel
import Definitions.hex_f3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGlobalModelOfLocalModels
import Definitions.hex_72.hex_91.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsTransitionMapRaisedModels
import Definitions.hex_30.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelDescentCoefficientField
import Definitions.hex_c0.hex_99.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsNormalModelAboveFiniteCover
import Definitions.hex_3d.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsModelBaseChangeOverring
import Definitions.hex_2d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CoefficientFieldIntegersDedekindFractionField
import Definitions.hex_be.hex_57.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ModuliSchemeLevelMapsHeckePoints
import Definitions.hex_80.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllSixAbelianSchemeLawsHold
import Definitions.hex_59.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSysGlobalModels
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.Models GlobalTheory.Models.Domination
open GlobalTheory GlobalTheory.GlobalAllLevels
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
variable {l₁ l : Level H} {Xo₁ : Moduli D l₁} {Xo : Moduli D l} {c₁ : Coeff l₁} {c : Coeff l}

theorem GlobalTheory.GlobalAllLevels.above_of_isTransition {V₁ V : Type} [CommRing V₁] [CommRing V] {β₁ : V₁ →+* c₁.F} {β : V →+* c.F}
    {Y₁ : Model Xo₁ c₁ β₁} {Y : Model Xo c β} {e : V₁ →+* V} {π : Y.X ⟶ Y₁.X} (h : IsTransition Y₁ Y e π) :
    ∃ (r : Xo.XF c ⟶ Xo₁.XF c₁) (ν : SABMap Y.oF.t Y₁.oF.t r), LevComp Y.oF Y₁.oF r ν ∧
      Nonempty ((ofModel Y).Above (ofModel Y₁) e r ν) := by sorry

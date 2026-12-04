-- Prove2me | Theorems.hex_b3.hex_45.Thm_GlobalTheory_EndRosati_add_left_of_cube
-- name    : GlobalTheory.EndRosati.add_left_of_cube
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T09:44:43.203221+00:00
-- url     : https://prove2.me/theorems/b3452ae1-9e58-5a22-9886-c8024b949737
-- title:
--   End Rosati: add left of cube
-- statement:
--   The End Rosati construction uses the add left of cube property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/LocGenOfThickenings.lean#L198-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/LocGenOfThickenings.lean#L198-L211

import Mathlib
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_30.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbelianSchemeGerms
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_e9.hex_be.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_KTrivExternalTensorPowerLineBundle
import Definitions.hex_c0.hex_49.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TrivOnOfSubsingleton
import Definitions.hex_2d.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsProjByOfIsPullback
import Definitions.hex_22.hex_da.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_AbelianProjectiveBaseChange
import Definitions.hex_ae.hex_82.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ComparisonTorusInvariant
import Definitions.hex_89.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_RosatiCubicalAdditive
import Definitions.hex_13.hex_03.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnifPreCAndCoordCorrespond
import Definitions.hex_30.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_LocGenOfThickenings
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.EndRosati
open GlobalTheory.CechPic
open TorusInvariance

theorem GlobalTheory.EndRosati.add_left_of_cube {P V : Type} [CommGroup P] [CommGroup V] (W : P → V) {x x' y a a' b : P}
    {c₁ c₂ v v₁ v₂ : V}
    (h₁ : 1 = W (x * x' * b) * (W (x * x'))⁻¹ * (W (x * b))⁻¹ * (W (x' * b))⁻¹ * W x * W x' * W b * (W 1)⁻¹ * c₁)
    (h₂ : 1 = W (a * a' * y) * (W (a * a'))⁻¹ * (W (a * y))⁻¹ * (W (a' * y))⁻¹ * W a * W a' * W y * (W 1)⁻¹ * c₂)
    (h : v * c₁ = c₂ * (v₁ * v₂)) :
    W (a * a' * y) * (W (a * a'))⁻¹ * (W y)⁻¹ * (W (x * x' * b))⁻¹ * W (x * x') * W b * v =
      (W (a * y) * (W a)⁻¹ * (W y)⁻¹ * (W (x * b))⁻¹ * W x * W b * v₁) *
        (W (a' * y) * (W a')⁻¹ * (W y)⁻¹ * (W (x' * b))⁻¹ * W x' * W b * v₂) := by sorry

-- Prove2me | Theorems.hex_ab.hex_5d.Thm_GlobalTheory_EndRosati_add_right_of_cube
-- name    : GlobalTheory.EndRosati.add_right_of_cube
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T09:44:49.644153+00:00
-- url     : https://prove2.me/theorems/ab5d203d-dabc-5478-ad9b-b25489ad872e
-- title:
--   End Rosati: add right of cube
-- statement:
--   The End Rosati construction uses the add right of cube property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/LocGenOfThickenings.lean#L213-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/LocGenOfThickenings.lean#L213-L227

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

theorem GlobalTheory.EndRosati.add_right_of_cube {P V : Type} [CommGroup P] [CommGroup V] (W : P → V) {x x' y a b b' : P}
    {c₁ c₂ v v₁ v₂ : V}
    (h₁ : 1 = W (y * b * b') * (W (y * b))⁻¹ * (W (y * b'))⁻¹ * (W (b * b'))⁻¹ * W y * W b * W b' * (W 1)⁻¹ * c₁)
    (h₂ : 1 = W (a * x * x') * (W (a * x))⁻¹ * (W (a * x'))⁻¹ * (W (x * x'))⁻¹ * W a * W x * W x' * (W 1)⁻¹ * c₂)
    (h : v * c₁ = c₂ * (v₁ * v₂)) :
    W (a * (x * x')) * (W a)⁻¹ * (W (x * x'))⁻¹ * (W (y * (b * b')))⁻¹ * W y * W (b * b') * v =
      (W (a * x) * (W a)⁻¹ * (W x)⁻¹ * (W (y * b))⁻¹ * W y * W b * v₁) *
        (W (a * x') * (W a)⁻¹ * (W x')⁻¹ * (W (y * b'))⁻¹ * W y * W b' * v₂) := by sorry

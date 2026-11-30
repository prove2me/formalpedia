-- Prove2me | Theorems.hex_ce.hex_17.Thm_GlobalTheory_TensorFinite_isFinite_of_comp
-- name    : GlobalTheory.TensorFinite.isFinite_of_comp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:14:48.601801+00:00
-- url     : https://prove2.me/theorems/ce17097c-7985-46cc-a4f7-cb8870612007
-- title:
--   Tensor Finite: is Finite of comp
-- statement:
--   The Tensor Finite construction uses the is Finite of comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/TensorMapFiniteOfSplit.lean#L27-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/TensorMapFiniteOfSplit.lean#L27-L33

import Mathlib
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_PowObjGeometricallyConnected
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_ac.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_TensorMapFiniteOfSplit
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Serre
open scoped CategoryTheory.Obj UpperHalfPlane TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TensorFinite
variable {S : Scheme.{0}}
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open scoped CategoryTheory.Obj UpperHalfPlane TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
variable {S : Scheme.{0}}

theorem GlobalTheory.TensorFinite.isFinite_of_comp {X Y Z : Over S} (f : X ⟶ Y) (g : Y ⟶ Z) [IsSeparated Y.hom]
    (h : IsFinite (f ≫ g).left) : IsFinite f.left := by sorry

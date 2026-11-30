-- Prove2me | Theorems.hex_61.hex_f2.Thm_GlobalTheory_TensorFinite_isFinite_id_pow_of_retract
-- name    : GlobalTheory.TensorFinite.isFinite_id_pow_of_retract
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:18:16.794442+00:00
-- url     : https://prove2.me/theorems/61f2e410-2223-42af-93f5-ce78256a9bc3
-- title:
--   Tensor Finite: is Finite id pow of retract
-- statement:
--   The Tensor Finite construction uses the is Finite id pow of retract property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/TensorMapFiniteOfSplit.lean#L62-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/TensorMapFiniteOfSplit.lean#L62-L71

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

theorem GlobalTheory.TensorFinite.isFinite_id_pow_of_retract {H K : Over S} [GrpObj H] [GrpObj K] [IsSeparated H.hom]
    [IsSeparated K.hom] (ρ : Retract H K) [IsMonHom ρ.i] (n : ℕ)
    (h : IsFinite ((𝟙 K) ^ n).left) : IsFinite ((𝟙 H) ^ n).left := by sorry

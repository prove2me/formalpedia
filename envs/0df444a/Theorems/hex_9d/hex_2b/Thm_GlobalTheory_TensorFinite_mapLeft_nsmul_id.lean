-- Prove2me | Theorems.hex_9d.hex_2b.Thm_GlobalTheory_TensorFinite_mapLeft_nsmul_id
-- name    : GlobalTheory.TensorFinite.mapLeft_nsmul_id
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:14:16.908834+00:00
-- url     : https://prove2.me/theorems/9d2b26d1-27aa-5d2f-87b4-870bfbb49cdd
-- title:
--   Tensor Finite: map Left nsmul id
-- statement:
--   The Tensor Finite construction uses the map Left nsmul id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/TensorMapFiniteOfSplit.lean#L73-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/TensorMapFiniteOfSplit.lean#L73-L79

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

theorem GlobalTheory.TensorFinite.mapLeft_nsmul_id {O : Type} [CommRing O] {M : Type} [AddCommGroup M] [Module O M]
    {G H : Over S} [GrpObj G] [GrpObj H] [IsCommMonObj G] [IsCommMonObj H] {a : OAct O G}
    {b : OAct O H} (t : IsTensor H b G a M) (n : ℕ) :
    t.mapLeft t (n • LinearMap.id) = (𝟙 H) ^ n := by sorry

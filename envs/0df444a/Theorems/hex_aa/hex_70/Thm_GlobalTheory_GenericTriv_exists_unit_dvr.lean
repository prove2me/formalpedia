-- Prove2me | Theorems.hex_aa.hex_70.Thm_GlobalTheory_GenericTriv_exists_unit_dvr
-- name    : GlobalTheory.GenericTriv.exists_unit_dvr
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T09:46:00.725536+00:00
-- url     : https://prove2.me/theorems/aa70d666-bfa1-5df1-a63f-32a11403138d
-- title:
--   Generic Triv: exists unit dvr
-- statement:
--   The Generic Triv construction uses the exists unit dvr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ExistsGenOfGenericFibre.lean#L86-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ExistsGenOfGenericFibre.lean#L86-L177

import Mathlib
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_PowObjGeometricallyConnected
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_d0.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_TangentLinearity_ConstPullback
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_c2.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingStalkGeneric
import Definitions.hex_5f.hex_65.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsDenomOfIsAffineOpen
import Definitions.hex_51.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsEquivOfIsPushout
import Definitions.hex_e5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ForallGeometricallyIntegralOfSmoothOfGeometrical
import Definitions.hex_1a.hex_84.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsGenOfGenericFibre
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
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.GenericTriv
variable {X Y Z : Scheme.{0}}

theorem GlobalTheory.GenericTriv.exists_unit_dvr {R V : Type} [CommRing R] [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    (g : R →+* V) (hg : Function.Injective g) (f : X ⟶ Sp R) (π : Y ⟶ X) (p : Y ⟶ Sp V) [Smooth p]
    [GeometricallyIntegral p] (hw : π ≫ f = p ≫ spMap g) (e : Sp R ⟶ X) (e' : Sp V ⟶ Y) (he : e' ≫ p = 𝟙 _)
    (he' : e' ≫ π = spMap g ≫ e) {N : LB X} (hN : N.IsLB) (σ : N.Sec) {a : R} (ha : a ≠ 0) (ρ : (N.pull e).Gen)
    (hρ : ∀ (Z : Scheme.{0}) (r : Z ⟶ Sp R) (z : Z) (i : N.ι), e (r z) ∈ N.U i →
      gs (r ≫ e) z (N.U i) (σ.f i) = cst r z a * (gm r z ((N.pull e).U fun _ => i) (ρ.s fun _ => i)).val)
    (hσ : ∀ (Z : Scheme.{0}) (r : Z ⟶ X) (z : Z) (i : N.ι), (f (r z)).asIdeal = ⊥ → r z ∈ N.U i →
      IsUnit (gs r z (N.U i) (σ.f i)))
    (y : Y) (i : N.ι) (hy : π y ∈ N.U i) : ∃ u, IsUnit u ∧ gs π y (N.U i) (σ.f i) = cst (π ≫ f) y a * u := by sorry

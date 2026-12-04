-- Prove2me | Theorems.hex_a2.hex_bf.Thm_GlobalTheory_TorsionUnram_exists_subalgebra_of_card
-- name    : GlobalTheory.TorsionUnram.exists_subalgebra_of_card
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:35:20.00089+00:00
-- url     : https://prove2.me/theorems/a2bf824a-1d0e-5f54-9a74-7ca0055102ed
-- title:
--   Torsion Unram: exists subalgebra of card
-- statement:
--   The Torsion Unram construction uses the exists subalgebra of card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsUnramifiedExtTorsionPointsGoodReduction.lean#L166-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsUnramifiedExtTorsionPointsGoodReduction.lean#L166-L200

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_56.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsDiscreteValuationRingOfMaximalIdealEqSpa
import Definitions.hex_4f.hex_46.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_BijectiveRestrictPointsOfEtaleOfHenselian
import Definitions.hex_27.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ValuationRingOfFlatOfFormallyUnramified
import Definitions.hex_3e.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsUnitNatCastSections
import Definitions.hex_3c.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsMulEquivOfIsGrpPullback
import Definitions.hex_d3.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CardTorsionPointsAbelianVarietyStatement
import Definitions.hex_9b.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnramifiedExtTorsionPointsGoodReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TorsionUnram

theorem GlobalTheory.TorsionUnram.exists_subalgebra_of_card {T Ω F : Type} [CommRing T] [IsDomain T]
    [IsDiscreteValuationRing T] [Field Ω] [Field F] [IsAlgClosed F] [Algebra T F]
    (X : Over (Sp T)) [Etale X.hom] [IsSeparated X.hom] (ρ : T →+* Ω) (hρ : IsLocalHom ρ)
    (hj : Function.Injective (algebraMap T F)) [Finite (Over.mk (spMap ρ) ⟶ X)]
    [Finite (Over.mk (spMap (algebraMap T F)) ⟶ X)]
    (hc : Nat.card (Over.mk (spMap (algebraMap T F)) ⟶ X) ≤ Nat.card (Over.mk (spMap ρ) ⟶ X)) :
    ∃ (T' : Subalgebra T F) (_ : IsDiscreteValuationRing T'),
      (∀ π : T, Irreducible π → Irreducible (algebraMap T T' π)) ∧
      ∀ x : Over.mk (spMap (algebraMap T F)) ⟶ X,
        ∃ x' : Sp T' ⟶ X.left, spMap (T'.val.toRingHom) ≫ x' = x.left := by sorry

-- Prove2me | Theorems.hex_53.hex_ba.Thm_GlobalTheory_StabTriv_torsion_fixed
-- name    : GlobalTheory.StabTriv.torsion_fixed
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T09:04:40.606451+00:00
-- url     : https://prove2.me/theorems/53ba8033-f01e-5300-b0a6-15a9c6750487
-- title:
--   Stab Triv: torsion fixed
-- statement:
--   The Stab Triv construction uses the torsion fixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/FiniteOrderAutomorphismFixingLevelTrivialOnFixed.lean#L39-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/FiniteOrderAutomorphismFixingLevelTrivialOnFixed.lean#L39-L91

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_4a.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SectionDivision
import Definitions.hex_92.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AuxiliaryInertOddPrime
import Definitions.hex_c4.hex_6b.Def_Development_AbelianVarietyTheory_Statements_HeckeInFamilies_GenericMemChart
import Definitions.hex_f7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDomainAndIsIntegrallyClosedAtPrimeOfSmoothOfCo
import Definitions.hex_f1.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PushEquivSymmLeft
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
import Definitions.hex_66.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsIsoStalkMapOfFlatOfSurjectiveOnStalks
import Definitions.hex_fd.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GenericPartDenseProOpen
import Definitions.hex_f5.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TorsionPointFixedOfGenericSectionsFixed
import Definitions.hex_e6.hex_42.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsTorsionSectionsOfRoot
import Definitions.hex_e1.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SerreLemmaSemiAbelian
import Definitions.hex_79.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CmModelCoefficientSubringDedekindCompatibleEmbed
import Definitions.hex_7a.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CmModelCoefficientInclusionsEtaleOpenImmersion
import Definitions.hex_f1.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FiniteOrderAutomorphismFixingLevelTrivialOnFixed
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068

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
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
noncomputable section
open GlobalTheory GlobalTheory.StabTriv

theorem GlobalTheory.StabTriv.torsion_fixed {X X' U' : Scheme.{0}} [IsLocallyNoetherian X'] (hN : Geo.Tor.IsNormalScheme X') (j : U' ⟶ X')
    [IsPreimmersion j] [Flat j] [IsDominant j] [QuasiCompact j] (p : X' ⟶ X) (G : Over X) [GrpObj G]
    (hG : IsSemiAbelian G) (G₀ : Over U') [GrpObj G₀] (ψ : G₀.left ⟶ G.left) (hψ : IsGrpPullback G₀ G (j ≫ p) ψ)
    (ρ : X ⟶ X) (φ : G.left ⟶ G.left) (hφ : IsGrpPullback G G ρ φ) (ρ' : X' ⟶ X') [IsIso ρ'] (hρ : ρ' ≫ p = p ≫ ρ)
    (r : U' ⟶ U') (hr : r ≫ j = j ≫ ρ') (n : ℕ) (hn : IsUnit (n : Γ(X', ⊤))) {I : Type} [Finite I]
    (σ : I → (𝟙_ (Over U') ⟶ G₀)) (hσ : ∀ i, σ i ^ n = 1)
    (hcov : ∀ (k : Type) [Field k] [IsAlgClosed k] (u : Sp k ⟶ U') (y : Over.mk u ⟶ G₀), y ^ n = 1 →
      ∃ i, y.left = u ≫ (σ i).left)
    (hfix : ∀ i, (σ i).left ≫ ψ ≫ φ = r ≫ (σ i).left ≫ ψ)
    (k : Type) [Field k] [IsAlgClosed k] (x : Sp k ⟶ X') (hx : x ≫ ρ' = x) (y : Over.mk (x ≫ p) ⟶ G)
    (hy : y ^ n = 1) : y.left ≫ φ = y.left := by sorry

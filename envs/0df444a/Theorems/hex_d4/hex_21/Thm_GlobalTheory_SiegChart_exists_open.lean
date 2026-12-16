-- Prove2me | Theorems.hex_d4.hex_21.Thm_GlobalTheory_SiegChart_exists_open
-- name    : GlobalTheory.SiegChart.exists_open
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:41:25.786862+00:00
-- url     : https://prove2.me/theorems/d421b373-d574-5ead-8f85-5cd68aff0074
-- title:
--   Sieg Chart: exists open
-- statement:
--   The Sieg Chart construction uses the exists open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SiegelFamilyBoundaryDivisor.lean#L70-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SiegelFamilyBoundaryDivisor.lean#L70-L84

import Mathlib
import Definitions.hex_4c.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSiegPull
import Definitions.hex_db.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmissibleBaseOfCompleteNormalLocalCharZero
import Definitions.hex_cf.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenAbelianLocus
import Definitions.hex_b6.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SiegelFamilyProperExtension
import Definitions.hex_e3.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SiegelPullbackDvrExtensionStatement
import Definitions.hex_5c.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompleteUnramifiedResidueLiftStatement
import Definitions.hex_1b.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteLocalDomainCoverStatement
import Definitions.hex_39.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SemiabelianTorusAfterSeparableStatement
import Definitions.hex_ed.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PsiUnitOnAbelianLocusUniformisation
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_4f.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AmplePointsLocalizedModel
import Definitions.hex_85.hex_88.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConeConditionsCoverModels
import Definitions.hex_3f.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniformisationCompleteLocalNormalPrime
import Definitions.hex_04.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsSemiAbelianOfProperGenericTorusExtensionSpecialFiber
import Definitions.hex_d5.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ModuliModelUltrametricPoints
import Definitions.hex_f8.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaNZOfPolAt
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal
import Definitions.hex_e3.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelObjectDescendsFgSubfield
import Definitions.hex_83.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EgaHolds
import Definitions.hex_80.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllSixAbelianSchemeLawsHold
import Definitions.hex_a4.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationLinearAndTorsion
import Definitions.hex_79.hex_26.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationTotalClosed
import Definitions.hex_5d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SiegelFamilyBoundaryDivisor
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_3c.hex_a7.Thm_GlobalTheory_KTrivGlob_exists_open
import Theorems.hex_96.hex_32.Thm_GlobalTheory_SecLift_exists_open
import Theorems.hex_b2.hex_de.Thm_GlobalTheory_TorusImage_exists_open
import Theorems.hex_d6.hex_d4.Thm_GlobalTheory_ZJ_GenericSplit_exists_open
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.ShFam GlobalTheory.Models GlobalTheory.SiegLoc GlobalTheory
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.SiegChart

theorem GlobalTheory.SiegChart.exists_open {o : Type} [CommRing o] {ζ : o} {g n : ℕ} {F : SFam g n ζ} {S : Scheme.{0}} {j : F.X ⟶ S}
    {G : Over S} [GrpObj G] {e : F.univ.A.left ⟶ G.left} (hG : IsSemiAbelian G) (hab : abLocus G = Set.range j)
    {R V : Type} [CommRing R] [IsDomain R] [IsLocalRing R] [CommRing V] [IsDomain V] (hR : IsCN R) (ψ : R →+* V)
    {ξ : Sp R ⟶ S} {G' : Over (Sp R)} [GrpObj G'] [IsCommMonObj G'] {π : G'.left ⟶ G.left}
    {D : DegData R (maximalIdeal R)} {A : PolAV (Sp (FractionRing R))} {U : Unif (maximalIdeal R) D A G'}
    (hU : IsUnifOf F j e ξ π U) (hr : Set.range (jK V ≫ spMap ψ ≫ ξ) ⊆ Set.range j) :
    ∃ W : Set (Sp R), IsOpen W ∧ (∀ y, PsiUnitOn D.toPre y W) ∧
      (⟨RingHom.ker ψ, RingHom.ker_isPrime ψ⟩ : PrimeSpectrum R) ∈ W := by sorry

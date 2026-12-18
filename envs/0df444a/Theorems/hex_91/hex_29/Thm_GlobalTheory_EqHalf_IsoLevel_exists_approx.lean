-- Prove2me | Theorems.hex_91.hex_29.Thm_GlobalTheory_EqHalf_IsoLevel_exists_approx
-- name    : GlobalTheory.EqHalf.IsoLevel.exists_approx
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T01:44:29.428842+00:00
-- url     : https://prove2.me/theorems/91292660-a571-544b-9d7a-db1f5e9c0eda
-- title:
--   Iso Level: exists approx
-- statement:
--   The Iso Level construction uses the exists approx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalHeightPrimeVanishing.lean#L261-L355
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalHeightPrimeVanishing.lean#L261-L355

import Mathlib
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_0e.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AwayAgree
import Definitions.hex_38.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NatCastNeZeroG
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
import Definitions.hex_df.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatMatTransposeMulGram
import Definitions.hex_73.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LengthLetters
import Definitions.hex_dd.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsogenyResultOfHodgeTateKernel
import Definitions.hex_e5.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralityResult
import Definitions.hex_40.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateKernelAtPoint
import Definitions.hex_b8.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteNormEqDrViaPower
import Definitions.hex_51.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentVectorsUniversalBasis
import Definitions.hex_8d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TangentSectionsOnNormalModel
import Definitions.hex_a2.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LieEigenspaceFrameCoordinatesComp
import Definitions.hex_b6.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UniqueIntegralLiftNormPInverse
import Definitions.hex_e5.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalHeightPrimeVanishing
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_7c.hex_e1.Thm_GlobalTheory_AdeleBaseChange_exists_approx
import Theorems.hex_55.hex_3a.Thm_GlobalTheory_BaseIdeleTriv_exists_approx
import Theorems.hex_ae.hex_49.Thm_GlobalTheory_EigenLieCompare_exists_approx
import Theorems.hex_9c.hex_5c.Thm_GlobalTheory_HeckeVal_exists_approx
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_b3.hex_8d.Thm_GlobalTheory_LevelCompare_exists_approx
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_d5.hex_00.Thm_GlobalTheory_UnRep_SmallMat_exists_approx
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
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
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_74.hex_a5.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux11__5b656cfe231c
import Theorems.hex_41.hex_2a.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux12__47cd1097fb73
import Theorems.hex_77.hex_58.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux1__46bcffb5dcdc
import Theorems.hex_d7.hex_9d.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux2__390a7bbeff16
import Theorems.hex_ef.hex_74.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux3__73b85d5b6fef
import Theorems.hex_5a.hex_a6.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_laurent_T_neg_one_mul_T_one__cb89f582ff5e
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.VertForm GlobalTheory.TrivFlag GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.TrueCx GlobalTheory.ConstLat
open scoped Classical
open GlobalTheory.EqHalf
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EqHalf GlobalTheory.EqHalf.IsoLevel
open Limits MonObj Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.ChTor GlobalTheory.LineNorm GlobalTheory.HalfGeo GlobalTheory.LocM.TanPair GlobalTheory.LieMet ReciprocityTheory.ChartRestriction.G.PullbackSections
open Formalism.MainNotions.DIV.Cons (intO)
open ReciprocityTheory.ChartRestriction.G.Pdiv (LieG ptMap dualScale)
open scoped TensorProduct NNReal Matrix
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {X : Scheme.{0}}
  {t : SAB H X}

theorem GlobalTheory.EqHalf.IsoLevel.exists_approx {p : ℕ} [Fact p.Prime] {v : Valuation ℂ_[p] ℝ≥0} [Fact ¬IsUnit (p : ↥(intO ℂ_[p]))]
    [IsAdicComplete (Ideal.span {(p : ↥(intO ℂ_[p]))}) ↥(intO ℂ_[p])] [HenselianLocalRing ↥(intO ℂ_[p])]
    [a1 : Algebra ℤ_[p] ↥(intO ℂ_[p])] [a2 : Algebra ℤ_[p] ℂ_[p]]
    [@IsScalarTower ℤ_[p] ↥(intO ℂ_[p]) ℂ_[p] a1.toSMul Algebra.toSMul a2.toSMul]
    {Λ : Type} [CommRing Λ] [StarRing Λ] (P : Point p v ↥(intO ℂ_[p]) Λ) (hcok : GlobalTheory.IndefiniteRowSideFullHecke.HodgeTateKernel.CokernelBound P)
    {z : Sp ↥(intO ℂ_[p]) ⟶ X} {π : P.G.left ⟶ t.G.left} (hπ : IsGrpPullback P.G t.G z π) {n N g : ℕ} (hn : 3 ≤ n)
    (χ : Fin N → TorsChar t z (p ^ n)) (s : Module.Basis (Fin N) ℤ_[p] P.T)
    (hc : ∀ m (w : Over.mk (spMap (algebraMap ↥(intO ℂ_[p]) ↥(intO ℂ_[p])) ≫ z) ⟶ t.G) (a : Pts P.A.A),
      w ^ (p ^ n) = 1 → a.left ≫ P.gen ≫ π = spMap (algebraMap ↥(intO ℂ_[p]) ℂ_[p]) ≫ w.left →
        algebraMap ↥(intO ℂ_[p]) ℂ_[p] ((χ m).χ _ w : ↥(intO ℂ_[p])) = (weil P.A (p ^ n) a ((s m).lev n) : ℂ_[p]))
    {u : Fin g → (Sp (DualNumber ℂ_[p]) ⟶ t.G.left)} (hu : ∀ l, IsTanAtG t (spMap (intO ℂ_[p]).subtype ≫ z) (u l))
    {Mc : Matrix (Fin N) (Fin g) ℂ_[p]} (hM : DlogVals t z χ u Mc) (cf : Fin g → ℂ_[p]) (hβ : ∀ m, ‖(Mc *ᵥ cf) m‖ ≤ 1) :
    ∃ b ∈ Submodule.span ℂ_[p] (Set.range P.bLie), ∀ m, ‖(Mc *ᵥ cf) m - P.pairV b (1 ⊗ₜ s m)‖ ≤ ‖(p : ℂ_[p])‖ ^ (n - 2) := by sorry

-- Prove2me | Theorems.hex_79.hex_60.Thm_GlobalTheory_Poinc_FibLat_latAt_of_isLab
-- name    : GlobalTheory.Poinc.FibLat.latAt_of_isLab
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:02:29.827495+00:00
-- url     : https://prove2.me/theorems/7960dd91-4c63-5372-b15d-ee88ba612fec
-- title:
--   Fib Lat: lat At of is Lab
-- statement:
--   The Fib Lat construction uses the lat At of is Lab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLabelledLatticeEquivOfCommonFibre.lean#L156-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLabelledLatticeEquivOfCommonFibre.lean#L156-L226

import Mathlib
import Definitions.hex_98.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtIffOfSpecializes
import Definitions.hex_97.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTorusTorsionPointStandardAlternatingForm
import Definitions.hex_f8.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLabelMapTorsionCharacters
import Definitions.hex_36.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LineBundleSymmetryHypothesisBaseChange
import Definitions.hex_72.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAdaptedBasisTestLattice
import Definitions.hex_37.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsMulPowMemOOfIsAffineOpen
import Definitions.hex_80.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllSixAbelianSchemeLawsHold
import Definitions.hex_54.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UTorsClosed
import Definitions.hex_da.hex_78.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_GenericExistsUniqueOActOfIsGrpPullback
import Definitions.hex_1d.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiAbelianHomExtensionHolds
import Definitions.hex_a2.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGrpPullbackGenMap
import Definitions.hex_93.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EndCharExistsOfIsMonHom
import Definitions.hex_8a.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLabOntoAndKer
import Definitions.hex_78.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BetaPos
import Definitions.hex_61.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsActIffIsDiagEnd
import Definitions.hex_a5.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMonHomRescaledRealisationSameGenericFibreStatement
import Definitions.hex_55.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreConstOfSpecialisationInvariantStatement
import Definitions.hex_6a.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusRankEqRankThetaGroupOfPointPerpStatement
import Definitions.hex_39.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericFibreSemiAbelianEndoTorsionExtendStatement
import Definitions.hex_ee.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericFibreIsoSpecialisesToFieldPointsStatement
import Definitions.hex_b0.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDvrFactorPointPadicAlgClosureStatement
import Definitions.hex_05.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EndomorphismMatrixTorsionAdjointOnCharactersStatement
import Definitions.hex_dc.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeOfUniformisationEqModelLatticeStatement
import Definitions.hex_d5.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonPullbackSemiAbelianDvrStatement
import Definitions.hex_aa.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaGroupOfPointEqAlongModelHomStatement
import Definitions.hex_5c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLabelledLatticeEquivOfCommonFibre
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_51.hex_78.Thm_GlobalTheory_HeckeTate_IsUnimod_adj
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_UnipotentInvariant_BiInvariant_transpose
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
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
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc GlobalTheory.TorusPart
open Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Poinc.Eq8
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.FibLat
variable {g n : ℕ} {F : SFam g n (zetaAway n)} {W : Matrix (Fin 8) (Fin 8) ℤ} {Z : Scheme.{0}} {i : F.X ⟶ Z}

theorem GlobalTheory.Poinc.FibLat.latAt_of_isLab (X₁ : Setup F W i) (ε₁ : Matrix (Fin 8) (Fin 8) ℤ → (X₁.ρ.P.A ⟶ X₁.ρ.P.A))
    (hε : IsDiagEnd F W X₁.ρ.P X₁.u ε₁) (Y : RatModel X₁.o₁ X₁.Ω₁) (hY : ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsNormalScheme Y.Z)
    (q : Y.Z ⟶ X₁.M.Z) (hq : Y.pt ≫ q = X₁.M.pt) (G : Over Y.Z) [GrpObj G] [IsCommMonObj G] (hG : IsSemiAbelian G)
    (A₀ : Over (Sp X₁.Ω₁)) [GrpObj A₀] (a₀ : A₀.left ⟶ X₁.ρ.P.A.left) (ψ : A₀.left ⟶ G.left)
    (ha₀ : IsGrpPullback A₀ X₁.ρ.P.A (spMap X₁.S.R.val.toRingHom) a₀) (hψ : IsGrpPullback A₀ G Y.pt ψ)
    (adj : Matrix (Fin 8) (Fin 8) ℤ → Matrix (Fin 8) (Fin 8) ℤ)
    (hadj : ∀ E, (W + W.transpose) * E = (adj E).transpose * (W + W.transpose)) (f : Matrix (Fin 8) (Fin 8) ℤ → (G ⟶ G))
    (hf : ∀ E (e₀ : A₀ ⟶ A₀), e₀.left ≫ a₀ = a₀ ≫ (ε₁ (adj E)).left → e₀.left ≫ ψ = ψ ≫ (f E).left)
    (gγ : X₁.S.Gam → (Over.mk Y.pt ⟶ G))
    (hγ : ∀ b (w : Sp X₁.Ω₁ ⟶ A₀.left), w ≫ A₀.hom = 𝟙 _ → w ≫ a₀ = spMap X₁.S.R.val.toRingHom ≫ (X₁.ρ.pt b).left →
      w ≫ ψ = (gγ b).left)
    (p : ℕ) [Fact p.Prime] {z₁ : X₁.M.Z} (c : CTrait X₁ p z₁) (y : Sp (OO p) ⟶ Y.Z) (hy : y ≫ q = c.y)
    (yy : X₁.S.Gam →+ ModN (X₁.S.r * X₁.S.N) (Fin 8 → c.T.D.toPre.X)) (hl : IsLab X₁ ε₁ c yy)
    (ζ : X₁.o₁ˣ) (hζ : (ζ : X₁.o₁) = X₁.S.ζ ^ (X₁.S.r * X₁.S.N)) (H : AddSubgroup X₁.S.Gam) (hH : yy.ker = H)
    (hext : ∀ t ∈ X₁.S.perp H, ExtNear (gγ t) (y (cPt p))) :
    ∃ cc : X₁.S.perp H → (Fin 8 → c.T.D.toPre.X) →+ ZMod (X₁.S.r * X₁.S.N),
      (∀ t b mu, yy b = QuotientAddGroup.mk mu → cc t mu = eStd X₁.S.g _ t.1 b) ∧
      LatAt f (fun t : X₁.S.perp H => gγ t.1) ζ (X₁.S.r * X₁.S.N) (matAct _) cc (y (cPt p)) := by sorry

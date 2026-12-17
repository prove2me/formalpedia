-- Prove2me | Theorems.hex_8f.hex_dc.Thm_GlobalTheory_ProdHodge_cov_appLE
-- name    : GlobalTheory.ProdHodge.cov_appLE
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:00:07.977958+00:00
-- url     : https://prove2.me/theorems/8fdc68f8-ce93-5dcc-bb75-214720eaea2c
-- title:
--   Prod Hodge: cov app LE
-- statement:
--   The Prod Hodge construction uses the cov app LE property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProductPolarizedThetaDegreeAdditive.lean#L74-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProductPolarizedThetaDegreeAdditive.lean#L74-L103

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_0c.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsL2OnDiagonalOfIsL2Metric_5bf3b6f86442b8ac
import Definitions.hex_06.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsHodgeCh2Omega
import Definitions.hex_df.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRegularCoverOfAlteration
import Definitions.hex_3a.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsCh2DegOfIsCInfNorm
import Definitions.hex_19.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCovEqMulVec
import Definitions.hex_20.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFlagModelOfIsIsometry
import Definitions.hex_88.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsProd
import Definitions.hex_a5.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsProductPolarizedAbelianStatement
import Definitions.hex_4a.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasThetaProdStatement
import Definitions.hex_d0.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexDegreeDirectSumStatement
import Definitions.hex_b0.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannDataProductProjectionStatement
import Definitions.hex_56.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaProductOrthogonalSumStatement
import Definitions.hex_d9.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductPolarizedThetaDegreeAdditive
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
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
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_e1.hex_c4.Thm_ReciprocityTheory_L2DbarEstimates_I_cov

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory NumberField
open Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.VB GlobalTheory.CxPts Matrix
open GlobalTheory.LieVB (omega omegaMap unitSec dUnit cotMap)
open GlobalTheory.Twist (resM)
open scoped ComplexOrder CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.ProdHodge

theorem GlobalTheory.ProdHodge.cov_appLE {S : Scheme.{0}} {P P' : PPAS S} {y : Sp ℂ ⟶ S} (d : P.RiemannData y)
    (d' : P'.RiemannData y) (π : P.A ⟶ P'.A) (Q : (Fin P.g → ℂ) →ₗ[ℂ] (Fin P'.g → ℂ))
    (hQ : ∀ z, (d'.u.ex (Q z)).left ≫ d'.φ = (d.u.ex z).left ≫ d.φ ≫ π.left)
    {W : P.A.left.Opens} {W' : P'.A.left.Opens} (k : W ≤ π.left ⁻¹ᵁ W')
    (h : ⊤ ≤ (y ≫ unitSec P.A) ⁻¹ᵁ W) (h' : ⊤ ≤ (y ≫ unitSec P'.A) ⁻¹ᵁ W') (f : Γ(P'.A.left, W')) :
    d.cov W (π.left.appLE W' W k f) = (LinearMap.toMatrix' Q)ᵀ *ᵥ d'.cov W' f := by sorry

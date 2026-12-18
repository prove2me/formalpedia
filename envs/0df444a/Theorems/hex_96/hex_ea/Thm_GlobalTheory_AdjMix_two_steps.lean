-- Prove2me | Theorems.hex_96.hex_ea.Thm_GlobalTheory_AdjMix_two_steps
-- name    : GlobalTheory.AdjMix.two_steps
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:01:21.828148+00:00
-- url     : https://prove2.me/theorems/96ea7f8f-464f-5775-8436-39ec9f7493d4
-- title:
--   Adj Mix: two steps
-- statement:
--   The Adj Mix construction uses the two steps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjacentFlagsHeightComparison.lean#L647-L672
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjacentFlagsHeightComparison.lean#L647-L672

import Mathlib
import Definitions.hex_eb.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqCurve
import Definitions.hex_52.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFlagCh2EqOfAdjacent
import Definitions.hex_89.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShortExactCompositionMetricCompat
import Definitions.hex_e5.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetMetricShortExactIsoIsometric
import Definitions.hex_14.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DensityInequalityLogOneSubCosSq
import Definitions.hex_13.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TraceAdjugateMulEqSumPermRing
import Definitions.hex_f5.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenericPointAsIdeal
import Definitions.hex_e3.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernMatrixIsForm
import Definitions.hex_fa.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernMatLinearCombination
import Definitions.hex_3e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedSubsetPartitionNull
import Definitions.hex_8a.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticVarietyPartitionDensity
import Definitions.hex_87.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BottChernMatrixIsFormStatement
import Definitions.hex_24.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShortExactVectorBundlesHeightCompareStatement
import Definitions.hex_a9.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjacentFlagsHeightComparison
import Theorems.hex_fc.hex_57.Thm_GlobalTheory_AdjFlag_two_steps
import Theorems.hex_64.hex_dd.Thm_GlobalTheory_FlatNorm_Generates_restrict
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_c4.hex_97.Thm_GlobalTheory_FrameBiextId_hX
import Theorems.hex_ec.hex_24.Thm_GlobalTheory_HermFrame_IsHermFrame_quot
import Theorems.hex_8c.hex_d5.Thm_GlobalTheory_HermFrame_IsPosFrame_quot
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_2f.hex_dd.Thm_GlobalTheory_QCoh_IsFlatOver_restrict
import Theorems.hex_94.hex_5d.Thm_GlobalTheory_SS_OrdProd_InSpan_quot
import Theorems.hex_5a.hex_24.Thm_GlobalTheory_TripleGlue_DensePart_restrict
import Theorems.hex_ba.hex_13.Thm_GlobalTheory_VB_IsVB_restrict
import Theorems.hex_6b.hex_d5.Thm_GlobalTheory_WeilMul_CommV_restrict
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
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_8d.hex_8d.Thm_ReciprocityTheory_MultiplicativeHeights_BlockPoly_restrict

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
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.Cartier GlobalTheory.ArInt GlobalTheory.MixDens
open scoped ComplexOrder
open GlobalTheory GlobalTheory.AdjMix
variable {k : Type} [CommRing k] {X : Scheme.{0}} {p : X ⟶ Sp k} {σ : k →+* ℂ} {d : ℕ}
variable {N : HermLB p}
variable [IsIntegral X] {A B V : X.Modules} {u : A ⟶ B} {q₂ : B ⟶ V} {w₂ : u ≫ q₂ = 0}
  (hS₂ : (ShortComplex.mk u q₂ w₂).ShortExact) {n : ℕ} (hA : IsVB A n) (hV : IsVB V (1 + 1))
  {h : VMetric p B (n + 1 + 1)} (H : h.IsCInf)
  {M L Q : X.Modules} {f : A ⟶ M} {g : M ⟶ B} {q₀ : M ⟶ L} {q₁ : B ⟶ Q} {w₀ : f ≫ q₀ = 0}
  {w₁ : g ≫ q₁ = 0} (hS₀ : (ShortComplex.mk f q₀ w₀).ShortExact)
  (hS₁ : (ShortComplex.mk g q₁ w₁).ShortExact) (hM : IsVB M (n + 1)) (hL : IsVB L 1)
  (hQ : IsVB Q 1) (hg : IsSubbundle g)
variable {M' L' Q' : X.Modules} {f' : A ⟶ M'} {g' : M' ⟶ B} {q₀' : M' ⟶ L'} {q₁' : B ⟶ Q'}
  {w₀' : f' ≫ q₀' = 0} {w₁' : g' ≫ q₁' = 0} (hS₀' : (ShortComplex.mk f' q₀' w₀').ShortExact)
  (hS₁' : (ShortComplex.mk g' q₁' w₁').ShortExact) (hM' : IsVB M' (n + 1)) (hL' : IsVB L' 1)
  (hQ' : IsVB Q' 1) (hg' : IsSubbundle g')

theorem GlobalTheory.AdjMix.two_steps (hC : Published.ArCalc) (hX : IsArithVar p (d + 1)) (hG : GenSmooth p (d + 1))
    (hu : f ≫ g = f' ≫ g') {x y x' y' : ℝ}
    (hx : IsSq d N (VMetric.det (VMetric.IsCInf.quot (S := .mk f q₀ w₀) hS₀ hA hL (H.restrict hg hM))) x)
    (hy : IsSq d N (VMetric.det (VMetric.IsCInf.quot (S := .mk g q₁ w₁) hS₁ hM hQ H)) y)
    (hx' : IsSq d N (VMetric.det (VMetric.IsCInf.quot (S := .mk f' q₀' w₀') hS₀' hA hL' (H.restrict hg' hM'))) x')
    (hy' : IsSq d N (VMetric.det (VMetric.IsCInf.quot (S := .mk g' q₁' w₁') hS₁' hM' hQ' H)) y') :
    x + y - (bcI N d (S := .mk f q₀ w₀) (h.restrict hg hM) hS₀ hA hL +
        bcI N d (S := .mk g q₁ w₁) h hS₁ hM hQ) =
      x' + y' - (bcI N d (S := .mk f' q₀' w₀') (h.restrict hg' hM') hS₀' hA hL' +
        bcI N d (S := .mk g' q₁' w₁') h hS₁' hM' hQ') := by sorry

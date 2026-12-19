-- Prove2me | Theorems.hex_89.hex_f2.Thm_UpperTheory_ConvolutionTheory_GM_termF
-- name    : UpperTheory.ConvolutionTheory.GM.termF
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T02:29:17.207961+00:00
-- url     : https://prove2.me/theorems/89f24213-7d9b-5ad0-91c3-af9a1bef8edf
-- title:
--   GM: term F
-- statement:
--   The GM construction uses the term F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/GeneralizedMeasures/InfAtFinEmb.lean#L181-L348
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/GeneralizedMeasures/InfAtFinEmb.lean#L181-L348

import Definitions.hex_79.hex_39.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_HeckeFinAlt
import Definitions.hex_b8.hex_3f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_RepOne
import Definitions.hex_4d.hex_6d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_TensF
import Definitions.hex_ca.hex_e3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_TensHt
import Definitions.hex_a0.hex_68.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_WordHt
import Definitions.hex_54.hex_23.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_PolyMem
import Definitions.hex_aa.hex_3d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_TensApply
import Definitions.hex_c7.hex_2c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_LocEmb
import Definitions.hex_66.hex_cb.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_InfAtFinEmb
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_d9.hex_97.Thm_Formalism_MainNotions_FormalGroupSystem_Pend_LowAt_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_f7.hex_18.Thm_GlobalTheory_Grow_ModGrowthExp_mono
import Theorems.hex_b6.hex_55.Thm_GlobalTheory_HilbertRecip_Over_mono
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_55.hex_3d.Thm_GroundTheory_Automorphic_MeasurablePartition_IsFine_mono
import Theorems.hex_5d.hex_8c.Thm_GroundTheory_Automorphic_RestrictedTensor_IsStable_mono
import Theorems.hex_d9.hex_65.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_mono
import Theorems.hex_b9.hex_f0.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_id
import Theorems.hex_85.hex_ad.Thm_GroundTheory_Automorphic_Sobolev_OpBound_mono
import Theorems.hex_b2.hex_6e.Thm_GroundTheory_Automorphic_Spherical_Bdd_mono
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono
import Theorems.hex_ca.hex_0c.Thm_UpperTheory_Top_VVle_mono
import Theorems.hex_77.hex_1f.Thm_UpperTheory_V_BShape_mono
import Theorems.hex_d3.hex_6f.Thm_UpperTheory_V_Chr_SumLe_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain MvPolynomial Filter
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum UpperTheory.ConvolutionTheory.C PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Geo
open GroundTheory.Global GroundTheory.Global.SemiLocal GroundTheory.Automorphic.Spherical
open UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.GM

theorem UpperTheory.ConvolutionTheory.GM.termF :
    ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [IsTotallyComplex F] [IsTotallyComplex E] (σ : E ≃ₐ[F] E),
    (∀ τ, τ ∈ Subgroup.zpowers σ) → (Module.finrank F E).Prime → ∀ n : ℕ, 0 < n →
    ∀ (μ : Measure (normOneGL F n)) [μ.IsHaarMeasure] (q : Pl F) (w₀ : PlacesOver E q) (q₀ : PlacesOver F q)
      (νF : Measure (archGroup F n)) [νF.IsHaarMeasure] (aF : TI F n) (L : Loc σ n q w₀) (ν : Fin n → ℤ), Good ν →
    ∀ 𝔣 : Side (Twist.id μ) (Module.finrank F E), IsSideF L νF aF ν 𝔣 → ∃ Y₀ : ℝ, 1 ≤ Y₀ ∧ ∀ κ : Finset (Pl F), (∀ w ∈ κ, w ∉ 𝔣.S) →
    ∀ (p : Pl F → MvPolynomial (Fin n) ℂ) (h : ∀ w : Pl F, GL (Fin n) (w.adicCompletion F) → ℂ), (∀ w ∈ κ, IsSph w (p w) (h w)) →
      (∀ w ∉ κ, h w = (GLnLocal.integralGL (w.adicCompletion F) n : Set _).indicator 1) → ∃ Y₁ : ℝ, 1 ≤ Y₁ ∧
    ∀ ev, 𝔣.toAmp.IsEv ev → ∀ (j : ℕ) (wd : List (Option (Ix F n))) (φ : ∀ v : Pl F, GL (Fin n) (v.adicCompletion F) → ℂ),
      (∀ v ∈ L.S, φ v = L.f v) → φ q = (iwCoset q fun i => (j : ℤ) * ν i).indicator 1 → (∀ v ∉ L.S, v ≠ q → φ v = h v) →
      ∃ f : TG F n, (∀ x, f x = avg (tensF (onInf (word νF aF (none :: wd))) φ) x) ∧
        Rop μ f = 𝔣.toAmp.A ∘L (ev (C (mono wd) * map C (∏ w ∈ κ, atPl w (p w))) ∘L 𝔣.Uq 0 ^ j) ∘L Rop μ 𝔣.g ∧
        Sup q₀ ν j (Y₁ * Y₀ ^ wd.length) f := by sorry

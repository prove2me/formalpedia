-- Prove2me | Theorems.hex_69.hex_99.Thm_UpperTheory_ConvolutionTheory_GM_termE
-- name    : UpperTheory.ConvolutionTheory.GM.termE
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T01:06:38.390777+00:00
-- url     : https://prove2.me/theorems/69993568-bba5-5671-a8ce-44ace1dbbf6e
-- title:
--   GM: term E
-- statement:
--   The GM construction uses the term E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/GeneralizedMeasures/ClopenTest.lean#L276-L381
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/GeneralizedMeasures/ClopenTest.lean#L276-L381

import Definitions.hex_22.hex_6f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_MeasureConditions_Cnd
import Definitions.hex_94.hex_59.Def_Development_AutomorphicArithmetic_AdelicGluing_FinprodLocalFactorsWithIwahoriAtPlace
import Definitions.hex_69.hex_ac.Def_Development_AutomorphicArithmetic_AdelicGluing_HeightBoundedOnSupportOfCompactTestFunctions
import Definitions.hex_89.hex_b7.Def_Development_AutomorphicArithmetic_AdelicGluing_ProdFnIsLocallyConstantHasCompactSupport
import Definitions.hex_79.hex_39.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_HeckeFinAlt
import Definitions.hex_b8.hex_3f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_RepOne
import Definitions.hex_38.hex_d1.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_ContinuousMapGL
import Definitions.hex_ca.hex_e3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_TensHt
import Definitions.hex_a0.hex_68.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_WordHt
import Definitions.hex_54.hex_23.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_PolyMem
import Definitions.hex_aa.hex_3d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_TensApply
import Definitions.hex_c7.hex_2c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_LocEmb
import Definitions.hex_80.hex_8f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_ClopenTest
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_55.hex_3d.Thm_GroundTheory_Automorphic_MeasurablePartition_IsFine_mono
import Theorems.hex_5d.hex_8c.Thm_GroundTheory_Automorphic_RestrictedTensor_IsStable_mono
import Theorems.hex_d9.hex_65.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_mono
import Theorems.hex_85.hex_ad.Thm_GroundTheory_Automorphic_Sobolev_OpBound_mono
import Theorems.hex_b2.hex_6e.Thm_GroundTheory_Automorphic_Spherical_Bdd_mono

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
open scoped Pointwise
open UpperTheory.ConvolutionTheory.GM.TE

theorem UpperTheory.ConvolutionTheory.GM.termE :
    ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [IsTotallyComplex F] [IsTotallyComplex E] (σ : E ≃ₐ[F] E),
    (∀ τ, τ ∈ Subgroup.zpowers σ) → (Module.finrank F E).Prime → ∀ n : ℕ, 0 < n →
    ∀ (μ : Measure (normOneGL E n)) [μ.IsHaarMeasure] (θ : Twist μ) (q : Pl F) (w₀ : PlacesOver E q)
      (νE : Measure (archGroup E n)) [νE.IsHaarMeasure] (aE : TI E n) (L : Loc σ n q w₀) (ν : Fin n → ℤ), Good ν →
    ∀ 𝔢 : Side θ (Module.finrank F E), IsSideE L νE aE ν 𝔢 → ∃ Y₀ : ℝ, 1 ≤ Y₀ ∧ ∀ κ : Finset (Pl E), (∀ w ∈ κ, w ∉ 𝔢.S) →
    ∀ (p : Pl E → MvPolynomial (Fin n) ℂ) (h : ∀ w : Pl E, GL (Fin n) (w.adicCompletion E) → ℂ), (∀ w ∈ κ, IsSph w (p w) (h w)) →
      (∀ w ∉ κ, h w = (GLnLocal.integralGL (w.adicCompletion E) n : Set _).indicator 1) → ∃ Y₁ : ℝ, 1 ≤ Y₁ ∧
    ∀ ev, 𝔢.toAmp.IsEv ev → ∀ (j : ℕ) (wd : List (Option (Ix E n))) (φ : ∀ v : Pl F, GL (Fin n) (CompletionsOver E v) → ℂ),
      (∀ v ∈ L.S, φ v = L.φ v) → φ q = iwFn w₀ (fun i => (j : ℤ) * ν i) →
      (∀ v ∉ L.S, v ≠ q → φ v = prodFn fun w : PlacesOver E v => h w.1) →
      ∃ f : TG E n, (∀ x, f x = avg (tensE (onInf (word νE aE (none :: wd))) φ) x) ∧
        Rop μ f = 𝔢.toAmp.A ∘L (ev (C (mono wd) * map C (∏ w ∈ κ, atPl w (p w))) ∘L 𝔢.Uq 0 ^ j) ∘L Rop μ 𝔢.g ∧
        Sup w₀ ν j (Y₁ * Y₀ ^ wd.length) f := by sorry

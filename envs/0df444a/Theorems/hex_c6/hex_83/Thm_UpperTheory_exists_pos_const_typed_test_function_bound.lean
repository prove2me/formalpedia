-- Prove2me | Theorems.hex_c6.hex_83.Thm_UpperTheory_exists_pos_const_typed_test_function_bound
-- name    : UpperTheory.exists_pos_const_typed_test_function_bound
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-19T02:31:14.667364+00:00
-- url     : https://prove2.me/theorems/c683ef3e-caf2-5048-8619-842e3760874c
-- title:
--   Upper Theory: exists pos const typed test function bound
-- statement:
--   The Upper Theory construction uses the exists pos const typed test function bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LyingOver/ExistsPosConstTypedTestFunctionBound.lean#L223-L299
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LyingOver/ExistsPosConstTypedTestFunctionBound.lean#L223-L299

import Mathlib
import Definitions.hex_dc.hex_0d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_TensFactor
import Definitions.hex_bf.hex_e5.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_TensFactorAlt
import Definitions.hex_38.hex_d1.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_ContinuousMapGL
import Definitions.hex_56.hex_64.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_TensEProd
import Definitions.hex_92.hex_26.Def_Development_AutomorphicArithmetic_LyingOver_ExistsPosConstTypedTestFunctionBound
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_2f.hex_f6.Thm_GroundTheory_Automorphic_HarishChandra_TopClose_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.CuspidalSpectrum GroundTheory.Global GroundTheory.Global.SemiLocal
open PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Geo UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C Formalism.BasicNotions GlobalTheory.PRep GlobalTheory.CuspRep GlobalTheory.SmGL GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets UpperTheory.ConvolutionTheory.L1
open scoped ComplexConjugate Classical InnerProductSpace
open UpperTheory.FiniteProductSplitting

theorem UpperTheory.exists_pos_const_typed_test_function_bound :
    ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E ≃ₐ[F] E) (n : ℕ), 0 < n →
        ∀ (μ : Measure (normOneGL E n)) [μ.IsHaarMeasure] (νE : Measure (archGroup E n)) [νE.IsHaarMeasure] (aE : TI E n)
          (q : Pl F) (w₀ : PlacesOver E q), GM.Split E q → ∀ T : Ty σ n q w₀,
        ∃ κ : ℝ, 0 < κ ∧ ∀ (L : GM.Loc σ n q w₀) (ψ : ∀ v : Pl F, Gw n (T.mk' v).1 → ℂ), T.Fits L ψ →
          ∀ (r : ℕ) (p : Fin r → Pl F), Function.Injective p → (∀ v, v ∈ T.sp ↔ v ∈ Set.range p) →
          ∀ [∀ i, MeasurableSpace (Gw n (T.mk' (p i)).1)] [∀ i, BorelSpace (Gw n (T.mk' (p i)).1)]
            (mm : ∀ i, Measure (Gw n (T.mk' (p i)).1)), (∀ i, (mm i).IsHaarMeasure ∧ mm i (T.J (T.mk' (p i)).1) = 1) →
          ∀ B : Fin r → LL μ →L[ℂ] LL μ, (∀ i, IsOloc μ (T.mk' (p i)).1 (mm i) (ψ (p i)) (B i)) →
          ∀ g : TG E n, (∀ x, g x = avg (tensE (GM.onInf aE) L.φ) x) →
            Rop μ g = (κ : ℂ) • (Oinf μ νE aE ∘L (List.ofFn B).prod ∘L prj (T.typed μ)) := by sorry

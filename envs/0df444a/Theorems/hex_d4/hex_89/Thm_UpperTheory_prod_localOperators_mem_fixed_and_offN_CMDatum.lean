-- Prove2me | Theorems.hex_d4.hex_89.Thm_UpperTheory_prod_localOperators_mem_fixed_and_offN_CMDatum
-- name    : UpperTheory.prod_localOperators_mem_fixed_and_offN_CMDatum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T02:14:34.507404+00:00
-- url     : https://prove2.me/theorems/d489a01f-00fb-5cf0-b3af-76d465640577
-- title:
--   Upper Theory: prod local Operators mem fixed and off N CMDatum
-- statement:
--   The Upper Theory construction uses the prod local Operators mem fixed and off N CMDatum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TwistedTraces/ProdLocalOperatorsMemFixedAndOffNCMDatum.lean#L77-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TwistedTraces/ProdLocalOperatorsMemFixedAndOffNCMDatum.lean#L77-L123

import Definitions.hex_e9.hex_9a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_TvDefs
import Definitions.hex_74.hex_7a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_EigBasic
import Definitions.hex_ec.hex_e2.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_CommPrj
import Definitions.hex_c7.hex_2c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_LocEmb
import Definitions.hex_f7.hex_a3.Def_Development_AutomorphicArithmetic_TwistedTraces_ProdLocalOperatorsMemFixedAndOffNCMDatum
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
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
open MeasureTheory NumberField IsDedekindDomain Filter GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.CuspidalSpectrum GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets GlobalTheory.PRep Formalism.BasicNotions GlobalTheory.CuspRep GlobalTheory.SmGL PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Geo GroundTheory.Global GroundTheory.Global.SemiLocal UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.L1 UpperTheory.ConvolutionTheory.C
open scoped ComplexConjugate Classical InnerProductSpace

theorem UpperTheory.prod_localOperators_mem_fixed_and_offN_CMDatum :
    ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E ≃ₐ[F] E) (n : ℕ) (μ : Measure (normOneGL E n)) [μ.IsHaarMeasure] (q : Pl F) (w₀ : PlacesOver E q)
        (T : Ty σ n q w₀) (r : ℕ) (p : Fin r → Pl F), Function.Injective p → (∀ i, p i ∈ nsS T) →
        ∀ [∀ u : Pl E, MeasurableSpace (Gw n u)] [∀ u : Pl E, BorelSpace (Gw n u)] (mm : ∀ u : Pl E, Measure (Gw n u)),
          (∀ u, (mm u).IsHaarMeasure) →
        ∀ (ψ : ∀ v : Pl F, Gw n (T.mk' v).1 → ℂ) (U : ∀ i, Subgroup (Gw n (T.mk' (p i)).1)),
          (∀ i, ∀ u ∈ U i, ∀ g, ψ (p i) (u * g) = ψ (p i) g) →
        ∀ B : Fin r → LL μ →L[ℂ] LL μ, (∀ i, IsOloc μ (T.mk' (p i)).1 (mm _) (ψ (p i)) (B i)) →
          (∀ f, (List.ofFn B).prod f ∈ ⨅ i, fixL μ (T.mk' (p i)).1 (U i)) ∧ (∀ f ∈ offN μ T, (List.ofFn B).prod f ∈ offN μ T) := by sorry

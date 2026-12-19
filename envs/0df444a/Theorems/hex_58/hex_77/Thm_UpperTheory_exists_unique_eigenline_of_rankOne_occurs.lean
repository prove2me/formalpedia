-- Prove2me | Theorems.hex_58.hex_77.Thm_UpperTheory_exists_unique_eigenline_of_rankOne_occurs
-- name    : UpperTheory.exists_unique_eigenline_of_rankOne_occurs
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T02:20:17.439311+00:00
-- url     : https://prove2.me/theorems/58770374-28e9-5e32-80a5-b73955b6ffd4
-- title:
--   Upper Theory: exists unique eigenline of rank One occurs
-- statement:
--   The Upper Theory construction uses the exists unique eigenline of rank One occurs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TwistedTraces/ExistsUniqueEigenlineOfRankOneOccurs.lean#L225-L290
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TwistedTraces/ExistsUniqueEigenlineOfRankOneOccurs.lean#L225-L290

import Definitions.hex_e9.hex_9a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_TvDefs
import Definitions.hex_74.hex_7a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_EigBasic
import Definitions.hex_1f.hex_9b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_OccursBasics
import Definitions.hex_ec.hex_e2.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_CommPrj
import Definitions.hex_c7.hex_2c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_LocEmb
import Definitions.hex_6d.hex_dd.Def_Development_AutomorphicArithmetic_TwistedTraces_ExistsUniqueEigenlineOfRankOneOccurs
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
open UpperTheory.TypeLine

theorem UpperTheory.exists_unique_eigenline_of_rankOne_occurs :
    ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure] (V : Submodule ℂ (LL μ)),
        IsSummand μ V → ∀ (w : Pl K) (τ : SmIrr (Gw n w)), Occurs μ V w τ → ∀ (J : Subgroup (Gw n w)) (χ : Gw n w → ℂ),
        CO J → IsChr J χ → RankOne μ V w J χ → V ⊓ eigL μ w J χ ≠ ⊥ →
        ∃ e : τ.V, e ≠ 0 ∧ (∀ g ∈ J, τ.ρ g e = χ g • e) ∧ ∀ x : τ.V, (∀ g ∈ J, τ.ρ g x = χ g • x) → ∃ c : ℂ, x = c • e := by sorry

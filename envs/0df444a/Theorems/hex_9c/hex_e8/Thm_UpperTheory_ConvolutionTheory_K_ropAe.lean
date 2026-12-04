-- Prove2me | Theorems.hex_9c.hex_e8.Thm_UpperTheory_ConvolutionTheory_K_ropAe
-- name    : UpperTheory.ConvolutionTheory.K.ropAe
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:39:15.626816+00:00
-- url     : https://prove2.me/theorems/9ce886c0-c929-5b09-b538-2e9ff30ba071
-- title:
--   K: rop Ae
-- statement:
--   The K construction uses the rop Ae property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/ConvolutionKernels/RopAe.lean#L7-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/ConvolutionKernels/RopAe.lean#L7-L20

import Definitions.hex_ff.hex_0b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_GalTwistEx
import Definitions.hex_10.hex_9b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_RopAe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField GroundTheory.Automorphic GroundTheory.Automorphic.CuspidalSpectrum GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.CuspidalProjection PositivityTheory.Rg.Tf.Core UpperTheory.ConvolutionTheory.K
open scoped InnerProductSpace

theorem UpperTheory.ConvolutionTheory.K.ropAe :
    ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (μ : Measure (G1 K n)) [μ.IsHaarMeasure] (f : CC K n),
      (∀ φ : L2 μ, (Rop μ f φ : RightCosetSpace (Gam K n) → ℂ) =ᵐ[quotientMeasure (Gam K n) μ]
        fun y => ⟪kv μ f (Quotient.out y), φ⟫_ℂ) ∧ ∀ γ ∈ Gam K n, ∀ x, kv μ f (γ * x) = kv μ f x := by sorry

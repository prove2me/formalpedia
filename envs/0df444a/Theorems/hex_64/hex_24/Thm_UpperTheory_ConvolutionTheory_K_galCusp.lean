-- Prove2me | Theorems.hex_64.hex_24.Thm_UpperTheory_ConvolutionTheory_K_galCusp
-- name    : UpperTheory.ConvolutionTheory.K.galCusp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:28:30.976557+00:00
-- url     : https://prove2.me/theorems/642488d1-d26c-537f-8903-570d2161c558
-- title:
--   K: gal Cusp
-- statement:
--   The K construction uses the gal Cusp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/ConvolutionKernels/GalCusp.lean#L11-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/ConvolutionKernels/GalCusp.lean#L11-L88

import Definitions.hex_e9.hex_d1.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_QmapPres
import Definitions.hex_3f.hex_a2.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_AdBasic
import Definitions.hex_1d.hex_78.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_PresOfOrder
import Definitions.hex_59.hex_1e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_AutOrder
import Definitions.hex_ff.hex_0b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_GalTwistEx
import Definitions.hex_1c.hex_1f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_GalCusp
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

theorem UpperTheory.ConvolutionTheory.K.galCusp :
    ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (μ : Measure (G1 K n)) [μ.IsHaarMeasure] (σ : K ≃+* K) (e : G1 K n ≃ₜ* G1 K n),
      (∀ g : G1 K n, ((e g : G1 K n) : AdelicGLn.AdelicGL K n) =
        Matrix.GeneralLinearGroup.map (Formalism.L2.Host.CT.adMap σ) (g : AdelicGLn.AdelicGL K n)) →
      (∀ g, e g ∈ Gam K n ↔ g ∈ Gam K n) → MeasurePreserving e μ μ → ∀ φ ψ : L2 μ, φ ∈ cuspidalL2 μ →
      ((ψ : RightCosetSpace (Gam K n) → ℂ) =ᵐ[quotientMeasure (Gam K n) μ]
        fun y => (φ : RightCosetSpace (Gam K n) → ℂ) (mk (Gam K n) (e (Quotient.out y)))) → ψ ∈ cuspidalL2 μ := by sorry

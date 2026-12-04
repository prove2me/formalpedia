-- Prove2me | Theorems.hex_ab.hex_4f.Thm_UpperTheory_ConvolutionTheory_K_inner_kv
-- name    : UpperTheory.ConvolutionTheory.K.inner_kv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:21:30.546786+00:00
-- url     : https://prove2.me/theorems/ab4fb169-c491-511e-8381-752af1843631
-- title:
--   K: inner kv
-- statement:
--   The K construction uses the inner kv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/ConvolutionKernels/GalTwistEx.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/ConvolutionKernels/GalTwistEx.lean#L17-L19

import Definitions.hex_ca.hex_8d.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_CuspDecayHeights_CuspDecay
import Definitions.hex_a1.hex_88.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTransport
import Definitions.hex_ff.hex_0b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_GalTwistEx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField GroundTheory.Automorphic GroundTheory.Automorphic.CuspidalSpectrum GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.CuspidalProjection PositivityTheory.Rg.Tf.Core
open scoped InnerProductSpace
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.K
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem UpperTheory.ConvolutionTheory.K.inner_kv (μ : Measure (G1 K n)) [μ.IsHaarMeasure] (a : CC K n) (x : G1 K n) (φ : L2 μ) :
    ⟪kv μ a x, φ⟫_ℂ = rconv (Gam K n) μ a φ x := by sorry

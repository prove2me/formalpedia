-- Prove2me | Theorems.hex_5e.hex_73.Thm_UpperTheory_locGL_eq_localEmbedding_and_KGL_eq_integralGL
-- name    : UpperTheory.locGL_eq_localEmbedding_and_KGL_eq_integralGL
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T00:55:41.556356+00:00
-- url     : https://prove2.me/theorems/5e7374a9-8176-53f6-a474-32c0a6760496
-- title:
--   Upper Theory: loc GL eq local Embedding and KGL eq integral GL
-- statement:
--   The Upper Theory construction uses the loc GL eq local Embedding and KGL eq integral GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/LocGLEqLocalEmbeddingAndKGLEqIntegralGL.lean#L9-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/LocGLEqLocalEmbeddingAndKGLEqIntegralGL.lean#L9-L31

import Definitions.hex_f5.hex_d9.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_DatDatum
import Definitions.hex_c7.hex_2c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_LocEmb
import Definitions.hex_3f.hex_95.Def_GroundTheory_GlobalFields_LocalFieldAtPlace
import Definitions.hex_0d.hex_2e.Def_Development_AutomorphicArithmetic_WhittakerHecke_LocGLEqLocalEmbeddingAndKGLEqIntegralGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C

theorem UpperTheory.locGL_eq_localEmbedding_and_KGL_eq_integralGL :
    ∀ (E : Type) [Field E] [NumberField E] (n : ℕ) (w : HeightOneSpectrum (𝓞 E)),
          (∀ g, GlobalTheory.CuspRep.locGL E n w g = AdelicGLn.localEmbedding w g) ∧
          GlobalTheory.LFun.KGL w n = GLnLocal.integralGL (w.adicCompletion E) n := by sorry

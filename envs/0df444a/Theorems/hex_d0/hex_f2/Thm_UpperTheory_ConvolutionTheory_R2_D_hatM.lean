-- Prove2me | Theorems.hex_d0.hex_f2.Thm_UpperTheory_ConvolutionTheory_R2_D_hatM
-- name    : UpperTheory.ConvolutionTheory.R2.D.hatM
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:34:36.805189+00:00
-- url     : https://prove2.me/theorems/d0f23ac0-8a77-5448-b582-0d8c9a0c403b
-- title:
--   D: hat M
-- statement:
--   The D construction uses the hat M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/ThetaReindexing/IntegralMulLeftAdele.lean#L21-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/ThetaReindexing/IntegralMulLeftAdele.lean#L21-L49

import Definitions.hex_48.hex_3e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_Smooth
import Definitions.hex_64.hex_28.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ThetaReindexing_IntegralMulLeftAdele
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open UpperTheory.ConvolutionTheory.R2
open scoped Classical

theorem UpperTheory.ConvolutionTheory.R2.D.hatM :
    ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsTotallyReal F] [IsTotallyComplex E] (D : Dat F E) (W : Weil D), ∀ (a : (A F)ˣ) φ v, hat (W.Om (mD a) φ).1 v = ((W.η.1 a : ℂˣ) : ℂ) * ((ab a : ℝ) : ℂ) *
      hat φ.1 ![a * v 0, ((a⁻¹ : (A F)ˣ) : A F) * v 1, a * v 2, a * v 3] := by sorry

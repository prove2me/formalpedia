-- Prove2me | Theorems.hex_4d.hex_18.Thm_UpperTheory_ConvolutionTheory_R2_C_measScale
-- name    : UpperTheory.ConvolutionTheory.R2.C.measScale
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:35:55.372204+00:00
-- url     : https://prove2.me/theorems/4d18187a-52a3-59ba-a4b5-3a8dc26aaa28
-- title:
--   C: meas Scale
-- statement:
--   The C construction uses the meas Scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/GaussianForms/MeasScale.lean#L10-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/GaussianForms/MeasScale.lean#L10-L27

import Definitions.hex_53.hex_52.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianForms_NApply
import Definitions.hex_96.hex_71.Def_CompanionTheory_AutomorphicTheory_UnitriangularMeasure_AdeleCoordinateMeasure_GJGlobalModulus
import Definitions.hex_cc.hex_2b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianForms_MeasScale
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
open UpperTheory.ConvolutionTheory.R2.C

theorem UpperTheory.ConvolutionTheory.R2.C.measScale :
    ∀ (F : Type) [Field F] [NumberField F] (a : (A F)ˣ) (f : V4 F → ℂ), ∫ v, f (fun i => (a : A F) * v i) ∂(adeleMeasurePi F) = (((ab a)⁻¹ ^ 4 : ℝ) : ℂ) * ∫ v, f v ∂(adeleMeasurePi F) := by sorry

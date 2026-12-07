-- Prove2me | Theorems.hex_b4.hex_64.Thm_UpperTheory_ConvolutionTheory_R2_C_pcMem
-- name    : UpperTheory.ConvolutionTheory.R2.C.pcMem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:44:58.434195+00:00
-- url     : https://prove2.me/theorems/b464b7b2-8061-58ba-b340-f0e09d83342e
-- title:
--   C: pc Mem
-- statement:
--   The C construction uses the pc Mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/GaussianForms/QuaternaryFormUnitScaling.lean#L49-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/GaussianForms/QuaternaryFormUnitScaling.lean#L49-L58

import Definitions.hex_53.hex_52.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianForms_NApply
import Definitions.hex_5f.hex_e5.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianForms_ChirpQ
import Definitions.hex_96.hex_99.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianForms_FtBasic
import Definitions.hex_10.hex_22.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ThetaReindexing_MapMulInvEqOne
import Definitions.hex_ff.hex_00.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianForms_QuaternaryFormUnitScaling
import Theorems.hex_74.hex_d7.Thm_Formalism_HC_D7_q4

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
variable {F : Type} [Field F] [NumberField F]

theorem UpperTheory.ConvolutionTheory.R2.C.pcMem :
    ∀ (F : Type) [Field F] [NumberField F] (δ : F), (∀ b φ y, Pc δ b φ y = ψ (b * q4 δ y) * ft4 δ (fun x => ψ (b * q4 δ x) * φ x) fun i => b * y i) ∧
    (δ ≠ 0 → ∀ b : (A F)ˣ, ∀ φ ∈ schwartzBruhatPi F (Fin 4), Pc δ (b : A F) φ ∈ schwartzBruhatPi F (Fin 4)) := by sorry

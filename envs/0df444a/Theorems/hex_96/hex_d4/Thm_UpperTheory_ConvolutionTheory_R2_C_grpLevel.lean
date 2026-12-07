-- Prove2me | Theorems.hex_96.hex_d4.Thm_UpperTheory_ConvolutionTheory_R2_C_grpLevel
-- name    : UpperTheory.ConvolutionTheory.R2.C.grpLevel
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T12:34:27.307849+00:00
-- url     : https://prove2.me/theorems/96d46e94-3303-5705-8ac8-2fac54e59c61
-- title:
--   C: grp Level
-- statement:
--   The C construction uses the grp Level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/GaussianForms/GrpLevel.lean#L81-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/GaussianForms/GrpLevel.lean#L81-L151

import Definitions.hex_53.hex_52.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianForms_NApply
import Definitions.hex_07.hex_5c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianForms_ImportsAlt
import Definitions.hex_ca.hex_fb.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianForms_NbBasis
import Definitions.hex_56.hex_a8.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianForms_TorusEq
import Definitions.hex_18.hex_af.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianForms_Place
import Definitions.hex_64.hex_c6.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianForms_GrpLevel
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

theorem UpperTheory.ConvolutionTheory.R2.C.grpLevel :
    ∀ (F : Type) [Field F] [NumberField F] (H : Subgroup (G1 F)), (∀ᶠ b in 𝓝 (0 : A F), b.1 = 0 → nU b ∈ H ∧ wW F * nU b * (wW F)⁻¹ ∈ H) → ∀ᶠ g in 𝓝 (1 : G1 F), InfOne g → g ∈ H := by sorry

-- Prove2me | Theorems.hex_af.hex_f0.Thm_UpperTheory_ConvolutionTheory_R2_C_level
-- name    : UpperTheory.ConvolutionTheory.R2.C.level
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T12:57:58.471909+00:00
-- url     : https://prove2.me/theorems/aff091db-7d25-5748-a711-169a6663888a
-- title:
--   C: level
-- statement:
--   The C construction uses the level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/GaussianForms/ImportsBis.lean#L11-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/GaussianForms/ImportsBis.lean#L11-L36

import Definitions.hex_53.hex_52.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianForms_NApply
import Definitions.hex_64.hex_c6.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianForms_GrpLevel
import Definitions.hex_e5.hex_f8.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianForms_NLevel
import Definitions.hex_c0.hex_6e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianForms_ImportsBis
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

theorem UpperTheory.ConvolutionTheory.R2.C.level :
    ∀ (F : Type) [Field F] [NumberField F] (δ : F) (η : (A F)ˣ →* ℂˣ) (Om : G1 F →* Module.End ℂ (S4 F)), IsOm δ η Om → ∀ φ, ∀ᶠ g in 𝓝 (1 : G1 F), InfOne g → Om g φ = φ := by sorry

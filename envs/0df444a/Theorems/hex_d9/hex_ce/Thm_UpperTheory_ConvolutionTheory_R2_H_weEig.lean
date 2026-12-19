-- Prove2me | Theorems.hex_d9.hex_ce.Thm_UpperTheory_ConvolutionTheory_R2_H_weEig
-- name    : UpperTheory.ConvolutionTheory.R2.H.weEig
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T00:52:30.372662+00:00
-- url     : https://prove2.me/theorems/d9ce90c0-4552-5083-bcbf-811579d0c81c
-- title:
--   H: we Eig
-- statement:
--   The H construction uses the we Eig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/UnramifiedSplitting/ContMkE.lean#L133-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/UnramifiedSplitting/ContMkE.lean#L133-L154

import Definitions.hex_08.hex_50.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnramifiedSplitting_SplitAt
import Definitions.hex_03.hex_c4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnramifiedSplitting_LcLaws
import Definitions.hex_5d.hex_25.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnramifiedSplitting_ContMkE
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
open UpperTheory.V.Af.Smo (Eig EigAt)
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.R2.H
open scoped Classical
open UpperTheory.ConvolutionTheory.R2.H.WhittakerCoefficientEigen

theorem UpperTheory.ConvolutionTheory.R2.H.weEig :
    ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (D : Dat F E) (Φ : GL (Fin 2) (A E) → ℂ), Continuous Φ →
      ((∀ γ g, Φ (ratGL E 2 γ * g) = Φ g) → ∀ u t h, WE D Φ (gl (nU (D.mkE u t)) * h) = ψ (-(2 * u)) * WE D Φ h) ∧
      (∀ w B, EigAt w B Φ → EigAt w B (WE D Φ)) ∧
      ∀ (Φ' : GL (Fin 2) (A E) → ℂ) (c : ℂ), Continuous Φ' → ∀ h, WE D (Φ + c • Φ') h = WE D Φ h + c * WE D Φ' h := by sorry

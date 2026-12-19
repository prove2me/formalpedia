-- Prove2me | Theorems.hex_74.hex_cd.Thm_UpperTheory_ConvolutionTheory_RankTwoDescent_Nz_Gd_translate
-- name    : UpperTheory.ConvolutionTheory.RankTwoDescent.Nz.Gd_translate
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T01:03:26.639628+00:00
-- url     : https://prove2.me/theorems/74cdd2e2-2d2d-53f9-91a2-fb4ba5fb5ae0
-- title:
--   Nz: Gd translate
-- statement:
--   The Nz construction uses the Gd translate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SplitEigenfunctions/CharacterNorms/TrTranslate.lean#L83-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SplitEigenfunctions/CharacterNorms/TrTranslate.lean#L83-L114

import Definitions.hex_55.hex_48.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CharacterNorms_IdeleNormEmbeddingNegOneReal
import Definitions.hex_f6.hex_fc.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CharacterNorms_TrTranslate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open UpperTheory.ConvolutionTheory.R2
open scoped Classical
open UpperTheory.ConvolutionTheory.R2.G (FS2 Rw nE row)
open UpperTheory.V.Af.Smo (EigAt)
open scoped ComplexOrder
open UpperTheory.ConvolutionTheory.RankTwoDescent
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.RankTwoDescent UpperTheory.ConvolutionTheory.RankTwoDescent.Nz
variable {E : Type} [Field E] [NumberField E]
variable [IsTotallyComplex E]

theorem UpperTheory.ConvolutionTheory.RankTwoDescent.Nz.Gd_translate {D : Dat ℚ E} {P : CuspSub E 2} {L N : ℕ} {φ : GL (Fin 2) (A E) → ℂ} (hG : Gd D P L N φ) (u : ℝ) :
    Gd D P L N (fun g => φ (g * hU D u)) := by sorry

-- Prove2me | Theorems.hex_95.hex_72.Thm_UpperTheory_standardAddChar_neg_archimedean_rat
-- name    : UpperTheory.standardAddChar_neg_archimedean_rat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T01:09:52.988799+00:00
-- url     : https://prove2.me/theorems/9572edc1-6970-5d33-9f66-937dfd8d7e0f
-- title:
--   Upper Theory: standard Add Char neg archimedean rat
-- statement:
--   The Upper Theory construction uses the standard Add Char neg archimedean rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/StandardAddCharNegArchimedeanRat.lean#L9-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/StandardAddCharNegArchimedeanRat.lean#L9-L29

import Definitions.hex_fd.hex_1e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CharacterNorms_ThInf
import Definitions.hex_42.hex_02.Def_Development_AutomorphicArithmetic_WhittakerHecke_StandardAddCharNegArchimedeanRat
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
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.RankTwoDescent UpperTheory.ConvolutionTheory.RankTwoDescent.TA
open UpperTheory.ConvolutionTheory.R2.G (FS2 nE)
open scoped Classical

theorem UpperTheory.standardAddChar_neg_archimedean_rat :
    ∀ x : ℝ, ψ (-(TR.sInf ℚ fun _ => x)) = Complex.exp (2 * Real.pi * Complex.I * x) := by sorry

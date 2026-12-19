-- Prove2me | Theorems.hex_91.hex_c0.Thm_UpperTheory_ConvolutionTheory_RankTwoDescent_Nz_em_aE
-- name    : UpperTheory.ConvolutionTheory.RankTwoDescent.Nz.em_aE
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T00:58:45.965449+00:00
-- url     : https://prove2.me/theorems/91c08e3e-1130-5daf-814c-17412b619a86
-- title:
--   Nz: em a E
-- statement:
--   The Nz construction uses the em a E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SplitEigenfunctions/CharacterNorms/IdeleNormEmbeddingNegOneReal.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SplitEigenfunctions/CharacterNorms/IdeleNormEmbeddingNegOneReal.lean#L21-L24

import Definitions.hex_d6.hex_d3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_Entire
import Definitions.hex_9e.hex_5a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianForms_SplitA
import Definitions.hex_55.hex_48.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CharacterNorms_IdeleNormEmbeddingNegOneReal
import Theorems.hex_e7.hex_06.Thm_GroundTheory_Automorphic_FourierWhittaker_mem_vecLattice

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
open GroundTheory.Automorphic.FourierWhittaker (vecLattice mem_vecLattice)
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.RankTwoDescent UpperTheory.ConvolutionTheory.RankTwoDescent.Nz
variable {E : Type} [Field E] [NumberField E]

theorem UpperTheory.ConvolutionTheory.RankTwoDescent.Nz.em_aE (a : (A ℚ)ˣ) : em E (aE a) = aE (ideleEmbedding ℚ E a) := by sorry

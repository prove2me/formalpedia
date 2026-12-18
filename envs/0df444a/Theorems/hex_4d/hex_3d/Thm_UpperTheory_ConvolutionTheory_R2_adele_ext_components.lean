-- Prove2me | Theorems.hex_4d.hex_3d.Thm_UpperTheory_ConvolutionTheory_R2_adele_ext_components
-- name    : UpperTheory.ConvolutionTheory.R2.adele_ext_components
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-17T22:49:34.543982+00:00
-- url     : https://prove2.me/theorems/4d3d7b58-896b-504f-9fd8-e6ef16f3d8c3
-- title:
--   R2: adele ext components
-- statement:
--   The R2 construction uses the adele ext components property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/UnitaryActions/FiniteProjectionSingleSame.lean#L74-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/UnitaryActions/FiniteProjectionSingleSame.lean#L74-L74

import Definitions.hex_03.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnitaryActions_ContinuousAdelicGL2OfContinuousEntries
import Definitions.hex_2d.hex_35.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnitaryActions_FiniteProjectionSingleSame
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
open Neutral.B1 Formalism.L2.Host GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Published GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open scoped Classical
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.R2
variable {F : Type} [Field F] [NumberField F]

theorem UpperTheory.ConvolutionTheory.R2.adele_ext_components (x : A F) : p2 F x = x.2 := by sorry

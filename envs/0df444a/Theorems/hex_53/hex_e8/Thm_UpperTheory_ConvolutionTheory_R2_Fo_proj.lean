-- Prove2me | Theorems.hex_53.hex_e8.Thm_UpperTheory_ConvolutionTheory_R2_Fo_proj
-- name    : UpperTheory.ConvolutionTheory.R2.Fo.proj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T22:56:35.84858+00:00
-- url     : https://prove2.me/theorems/53e8c5a6-b089-51bf-93ef-7b100b71c162
-- title:
--   Fo: proj
-- statement:
--   The Fo construction uses the proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/FockOperators/MixApply.lean#L32-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/FockOperators/MixApply.lean#L32-L49

import Definitions.hex_fc.hex_74.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_FockOperators_XApply
import Definitions.hex_d3.hex_fd.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_FockOperators_MixApply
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
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.R2.Fo
open scoped Classical

theorem UpperTheory.ConvolutionTheory.R2.Fo.proj :
    ∀ (F : Type) [Field F] [NumberField F], ∃ pi pf : G1 F →* G1 F, Continuous pf ∧ ∀ g, FinOne (pi g) ∧ InfOne (pf g) ∧ pi g * pf g = g ∧
    (∀ i j, (pi g i j).1 = (g i j).1) ∧ ∀ i j, (pf g i j).2 = (g i j).2 := by sorry

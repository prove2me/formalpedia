-- Prove2me | Theorems.hex_97.hex_e7.Thm_UpperTheory_ConvolutionTheory_K_qhtBasic
-- name    : UpperTheory.ConvolutionTheory.K.qhtBasic
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:32:08.765817+00:00
-- url     : https://prove2.me/theorems/97e7cd70-6976-57f1-bab4-8c509df49749
-- title:
--   K: qht Basic
-- statement:
--   The K construction uses the qht Basic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/ConvolutionKernels/QhtBasic.lean#L81-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/ConvolutionKernels/QhtBasic.lean#L81-L95

import Definitions.hex_ff.hex_0b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_GalTwistEx
import Definitions.hex_6c.hex_a0.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsHeight
import Definitions.hex_ef.hex_bf.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_QhtBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField GroundTheory.Automorphic GroundTheory.Automorphic.CuspidalSpectrum GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.CuspidalProjection PositivityTheory.Rg.Tf.Core UpperTheory.ConvolutionTheory.K
open scoped InnerProductSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.Reduction
open IsDedekindDomain

theorem UpperTheory.ConvolutionTheory.K.qhtBasic :
    ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), (∀ x : G1 K n, 1 ≤ qht x) ∧ (∀ γ ∈ Gam K n, ∀ x : G1 K n, qht (γ * x) = qht x) ∧
      Measurable fun y : RightCosetSpace (Gam K n) => qht (Quotient.out y : G1 K n) := by sorry

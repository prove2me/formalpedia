-- Prove2me | Theorems.hex_ba.hex_bb.Thm_UpperTheory_zC_succ_eq_and_envelopingAction_compatible
-- name    : UpperTheory.zC_succ_eq_and_envelopingAction_compatible
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-19T02:07:58.666478+00:00
-- url     : https://prove2.me/theorems/babbcb08-19d9-5305-bcb4-ed4f4f910f04
-- title:
--   Upper Theory: z C succ eq and enveloping Action compatible
-- statement:
--   The Upper Theory construction uses the z C succ eq and enveloping Action compatible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/ZCSuccEqAndEnvelopingActionCompatible.lean#L43-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/ZCSuccEqAndEnvelopingActionCompatible.lean#L43-L61

import Definitions.hex_6e.hex_2c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_ZSpec
import Definitions.hex_12.hex_b7.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_CapZcMemOfE
import Definitions.hex_c7.hex_62.Def_Development_AutomorphicArithmetic_WhittakerHecke_ZCSuccEqAndEnvelopingActionCompatible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C

theorem UpperTheory.zC_succ_eq_and_envelopingAction_compatible :
    ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (n : ℕ),
          (∀ (τ : E →+* ℂ) (i : Fin n), UpperTheory.ConvolutionTheory.BW.zC E n τ (i + 1) = zc τ i) ∧
          ∀ (u : UC E n) (φ : GlobalTheory.CuspRep.Sm E n), (UpperTheory.V.Cm.uC E n u φ).1 = (uAct u (UpperTheory.V.Cm.smEq E n φ)).1 := by sorry

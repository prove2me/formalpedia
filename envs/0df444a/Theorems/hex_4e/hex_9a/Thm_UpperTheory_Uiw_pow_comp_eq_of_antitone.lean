-- Prove2me | Theorems.hex_4e.hex_9a.Thm_UpperTheory_Uiw_pow_comp_eq_of_antitone
-- name    : UpperTheory.Uiw_pow_comp_eq_of_antitone
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T02:04:39.622245+00:00
-- url     : https://prove2.me/theorems/4e9a4913-98e0-556a-8c4d-76f4333ff201
-- title:
--   Upper Theory: Uiw pow comp eq of antitone
-- statement:
--   The Upper Theory construction uses the Uiw pow comp eq of antitone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TwistedTraces/UiwPowCompEqOfAntitone.lean#L40-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TwistedTraces/UiwPowCompEqOfAntitone.lean#L40-L53

import Definitions.hex_e6.hex_ec.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_OfinProd
import Definitions.hex_8f.hex_64.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_HopOloc
import Definitions.hex_4e.hex_64.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_UiwPow
import Definitions.hex_e8.hex_08.Def_Development_AutomorphicArithmetic_TwistedTraces_UiwPowCompEqOfAntitone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Filter GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.CuspidalSpectrum GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets GlobalTheory.PRep Formalism.BasicNotions GlobalTheory.CuspRep GlobalTheory.SmGL PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Geo UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.GM UpperTheory.ConvolutionTheory.C
open scoped InnerProductSpace

theorem UpperTheory.Uiw_pow_comp_eq_of_antitone :
    ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure] (w : Pl K) [MeasurableSpace (Gw n w)] [BorelSpace (Gw n w)]
        (m : Measure (Gw n w)) [m.IsHaarMeasure] (e : Fin n → ℤ) (j : ℕ) (T T' : LL μ →L[ℂ] LL μ), Antitone e →
        IsOloc μ w m ((iwCoset w 0).indicator 1) T → IsOloc μ w m ((iwCoset w (j • e)).indicator 1) T' →
        (Uiw μ w e ^ j) ∘L T = T' := by sorry

-- Prove2me | Theorems.hex_b5.hex_26.Thm_GroundTheory_Automorphic_FourierWhittaker_vecCoeff_zero_eq_setIntegral_low
-- name    : GroundTheory.Automorphic.FourierWhittaker.vecCoeff_zero_eq_setIntegral_low
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T23:06:16.947067+00:00
-- url     : https://prove2.me/theorems/b5268903-5723-5fae-9079-f2390301e224
-- title:
--   Fourier Whittaker: vec Coeff zero eq set Integral low
-- statement:
--   The Fourier Whittaker construction uses the vec Coeff zero eq set Integral low property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/Single.lean#L302-L317
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/Single.lean#L302-L317

import Mathlib
import Definitions.hex_f3.hex_0c.Def_GroundTheory_AutomorphicForms_FourierWhittaker_PartialCoeffBlockGLEqOfVecMulEq
import Definitions.hex_a8.hex_ff.Def_GroundTheory_AutomorphicForms_FourierWhittaker_Single
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding MeasureTheory Topology Set Filter IsDedekindDomain Matrix
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.FourierWhittaker
open AutomorphicForm
variable {K : Type*} [Field K] [NumberField K]
variable {n : ℕ}

theorem GroundTheory.Automorphic.FourierWhittaker.vecCoeff_zero_eq_setIntegral_low {ϕ : AdelicGLn.AdelicGL K n → ℂ} (hϕ : Continuous ϕ)
    {k : ℕ} (hk : k < n) (g : AdelicGLn.AdelicGL K n) :
    vecCoeff (fun x => partialCoeff ϕ (k + 1) (colGL k x * g)) 0 =
      ∫ B in vecDomain K (LowPos n k), (GroundTheory.Global.adelicChar K (-supSum (k + 1) (extLow B)) : ℂ) *
        ∫ A in vecDomain K (AutomorphicForm.UPos n k), ϕ (uGL (extLow B + extU A) * g)
          ∂vecMeasure K (AutomorphicForm.UPos n k) ∂vecMeasure K (LowPos n k) := by sorry

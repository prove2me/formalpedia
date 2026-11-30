-- Prove2me | Theorems.hex_63.hex_f5.Thm_GroundTheory_Automorphic_FourierWhittaker_setIntegral_geCols
-- name    : GroundTheory.Automorphic.FourierWhittaker.setIntegral_geCols
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T23:06:16.935582+00:00
-- url     : https://prove2.me/theorems/63f5831e-04ca-536e-9b2d-12a0912a233c
-- title:
--   Fourier Whittaker: set Integral ge Cols
-- statement:
--   The Fourier Whittaker construction uses the set Integral ge Cols property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/Single.lean#L193-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/Single.lean#L193-L199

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

theorem GroundTheory.Automorphic.FourierWhittaker.setIntegral_geCols (k : ℕ) (hk : k < n) {H : (Pos n → 𝔸[K]) → ℂ} (hH : Continuous H) :
    ∫ Z in vecDomain K (GePos n k), H (extGe Z) ∂vecMeasure K (GePos n k) =
      ∫ x in vecDomain K (Fin k), ∫ Y in vecDomain K (GePos n (k + 1)),
        H (extGe Y + colX k x) ∂vecMeasure K (GePos n (k + 1)) ∂vecMeasure K (Fin k) := by sorry

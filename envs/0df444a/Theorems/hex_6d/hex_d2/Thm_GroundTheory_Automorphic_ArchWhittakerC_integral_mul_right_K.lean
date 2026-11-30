-- Prove2me | Theorems.hex_6d.hex_d2.Thm_GroundTheory_Automorphic_ArchWhittakerC_integral_mul_right_K
-- name    : GroundTheory.Automorphic.ArchWhittakerC.integral_mul_right_K
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:42:54.767207+00:00
-- url     : https://prove2.me/theorems/6dd253e1-a57d-5f37-9552-838b1bec7e07
-- title:
--   Arch Whittaker C: integral mul right K
-- statement:
--   The Arch Whittaker C construction uses the integral mul right K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/ComplexWhittaker/InstMeasurableSpaceU2.lean#L42-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/ComplexWhittaker/InstMeasurableSpaceU2.lean#L42-L44

import Mathlib
import Definitions.hex_ec.hex_09.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_ComplexWhittaker_ExpEqOfHasDerivAt
import Definitions.hex_34.hex_f7.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_ComplexWhittaker_InstMeasurableSpaceU2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ArchWhittakerC
open Matrix MeasureTheory

theorem GroundTheory.Automorphic.ArchWhittakerC.integral_mul_right_K {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : U2 → E)
    (g : U2) : ∫ k, f (k * g) ∂μK = ∫ k, f k ∂μK := by sorry

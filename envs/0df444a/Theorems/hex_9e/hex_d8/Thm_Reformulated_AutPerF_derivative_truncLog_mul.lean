-- Prove2me | Theorems.hex_9e.hex_d8.Thm_Reformulated_AutPerF_derivative_truncLog_mul
-- name    : Reformulated.AutPerF.derivative_truncLog_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T11:10:29.828583+00:00
-- url     : https://prove2.me/theorems/9ed8562c-bcf6-402d-b6bd-65443e669675
-- title:
--   Aut Per F: derivative trunc Log mul
-- statement:
--   The Aut Per F construction uses the derivative trunc Log mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CrystallinePeriods/DeRhamLog.lean#L19-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CrystallinePeriods/DeRhamLog.lean#L19-L32

import Mathlib
import Definitions.hex_77.hex_1c.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_DeRhamMap
import Definitions.hex_09.hex_ff.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_ExistsFactorialMulEqPow
import Definitions.hex_a4.hex_84.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_DeRhamLog
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Ideal Polynomial
open Reformulated Reformulated.AutPerF
universe u v
variable {B : Type*} [CommRing B] [Algebra ℚ B]

theorem Reformulated.AutPerF.derivative_truncLog_mul (N : ℕ) (z : B[X]) (hz : z ^ N = 0) :
    derivative (truncLog N z) * (1 + z) = derivative z := by sorry

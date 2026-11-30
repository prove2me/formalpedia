-- Prove2me | Theorems.hex_7a.hex_36.Thm_Reformulated_AutPerF_AinfInv_gamma_mul_gamma
-- name    : Reformulated.AutPerF.AinfInv.gamma_mul_gamma
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:25:14.314052+00:00
-- url     : https://prove2.me/theorems/7a3635ff-6f72-463a-b2e3-99d70824db22
-- title:
--   Ainf Inv: gamma mul gamma
-- statement:
--   The Ainf Inv construction uses the gamma mul gamma property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CrystallinePeriods/CrisTheta.lean#L39-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CrystallinePeriods/CrisTheta.lean#L39-L42

import Mathlib
import Definitions.hex_09.hex_ff.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_ExistsFactorialMulEqPow
import Definitions.hex_66.hex_4a.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_CrisTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Ideal
open scoped Nat
open Reformulated Reformulated.AutPerF
universe u v w
variable {p : ℕ} [Fact p.Prime]
variable {R : Type u} [CommRing R] [Fact ¬IsUnit (p : R)]
open Reformulated.AutPerF.AinfInv

theorem Reformulated.AutPerF.AinfInv.gamma_mul_gamma (m n : ℕ) (x : AinfInv p R) :
    gamma m x * gamma n x = (m + n).choose m * gamma (m + n) x := by sorry

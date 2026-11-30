-- Prove2me | Theorems.hex_73.hex_12.Thm_Reformulated_AutPerF_Bcris_smul_logTeich
-- name    : Reformulated.AutPerF.Bcris.smul_logTeich
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:26:10.944889+00:00
-- url     : https://prove2.me/theorems/73127a89-16e2-5bb1-aa98-153124a8de07
-- title:
--   Bcris: smul log Teich
-- statement:
--   The Bcris construction uses the smul log Teich property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CrystallinePeriods/Action.lean#L207-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CrystallinePeriods/Action.lean#L207-L208

import Mathlib
import Definitions.hex_09.hex_ff.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_ExistsFactorialMulEqPow
import Definitions.hex_77.hex_1c.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_DeRhamMap
import Definitions.hex_23.hex_20.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Action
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
open Reformulated Reformulated.AutPerF
universe u
variable {p : ℕ} [Fact p.Prime]
variable {R : Type u} [CommRing R] {G : Type*} [Group G] [MulSemiringAction G R]
variable [Fact ¬IsUnit (p : R)]
variable [IsAdicComplete (span {(p : R)}) R]

theorem Reformulated.AutPerF.Bcris.smul_logTeich (g : G) (η : tateModule p R) :
    g • Bcris.logTeich η = Bcris.logTeich (g • η) := by sorry

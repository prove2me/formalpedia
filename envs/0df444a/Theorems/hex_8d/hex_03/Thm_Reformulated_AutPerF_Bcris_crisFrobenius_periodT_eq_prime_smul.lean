-- Prove2me | Theorems.hex_8d.hex_03.Thm_Reformulated_AutPerF_Bcris_crisFrobenius_periodT_eq_prime_smul
-- name    : Reformulated.AutPerF.Bcris.crisFrobenius_periodT_eq_prime_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:53:12.468635+00:00
-- url     : https://prove2.me/theorems/8d0344df-d483-4496-bf5f-93b90acc0342
-- title:
--   Bcris: cris Frobenius period T eq prime smul
-- statement:
--   The Bcris construction uses the cris Frobenius period T eq prime smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CrystallinePeriods/Period.lean#L138-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CrystallinePeriods/Period.lean#L138-L138

import Mathlib
import Definitions.hex_09.hex_ff.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_ExistsFactorialMulEqPow
import Definitions.hex_c6.hex_b8.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_MapEqPadicPowCyclotomicCharacter
import Definitions.hex_8f.hex_03.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Period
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
universe u v
variable {p : ℕ} [Fact p.Prime]
variable {R : Type u} [CommRing R] [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
open tateModule
variable [IsDomain R] [ValuationRing R] [IsAlgClosed (FractionRing R)] [CharZero R]
variable (p R)

theorem Reformulated.AutPerF.Bcris.crisFrobenius_periodT_eq_prime_smul : Bcris.frob p R (Bcris.t p R) = p * Bcris.t p R := by sorry

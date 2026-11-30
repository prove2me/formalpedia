-- Prove2me | Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
-- name    : Reformulated.AutPerF.Bst.polynomialEquiv_C
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:50:49.274992+00:00
-- url     : https://prove2.me/theorems/a7f05726-2e25-43d1-9b13-19567cd5e062
-- title:
--   Bst: polynomial Equiv C
-- statement:
--   The Bst construction uses the polynomial Equiv C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CrystallinePeriods/Period.lean#L226-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CrystallinePeriods/Period.lean#L226-L227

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
open Reformulated.AutPerF.Bst
open Polynomial
variable [IsDomain R] [CharZero R] [ValuationRing R]

theorem Reformulated.AutPerF.Bst.polynomialEquiv_C (ϖ : PFlat p R) (x : Bcris p R) :
    polynomialEquiv ϖ (C x) = algebraMap _ _ x := by sorry

-- Prove2me | Theorems.hex_71.hex_fd.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_apply
-- name    : Reformulated.AutPerF.Bst.polynomialEquiv_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:25:32.579053+00:00
-- url     : https://prove2.me/theorems/71fdf0c8-9089-5d16-b753-b911866addfc
-- title:
--   Bst: polynomial Equiv apply
-- statement:
--   The Bst construction uses the polynomial Equiv apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CrystallinePeriods/Period.lean#L220-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CrystallinePeriods/Period.lean#L220-L221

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

theorem Reformulated.AutPerF.Bst.polynomialEquiv_apply (ϖ : PFlat p R) (f : (Bcris p R)[X]) :
    polynomialEquiv ϖ f = aeval (logFlat ϖ) f := by sorry

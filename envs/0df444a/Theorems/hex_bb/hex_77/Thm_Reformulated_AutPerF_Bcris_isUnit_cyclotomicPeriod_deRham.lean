-- Prove2me | Theorems.hex_bb.hex_77.Thm_Reformulated_AutPerF_Bcris_isUnit_cyclotomicPeriod_deRham
-- name    : Reformulated.AutPerF.Bcris.isUnit_cyclotomicPeriod_deRham
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:51:31.742808+00:00
-- url     : https://prove2.me/theorems/bb77d0b2-1f35-4926-a777-b3a9b2150ff7
-- title:
--   Bcris: is Unit cyclotomic Period de Rham
-- statement:
--   The Bcris construction uses the is Unit cyclotomic Period de Rham property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CrystallinePeriods/Period.lean#L127-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CrystallinePeriods/Period.lean#L127-L127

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

theorem Reformulated.AutPerF.Bcris.isUnit_cyclotomicPeriod_deRham : IsUnit (Bcris.t p R) := by sorry

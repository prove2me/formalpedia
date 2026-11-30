-- Prove2me | Theorems.hex_67.hex_94.Thm_Reformulated_AutPerF_Bcris_map_t
-- name    : Reformulated.AutPerF.Bcris.map_t
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:24:43.321986+00:00
-- url     : https://prove2.me/theorems/6794f8e6-1071-4cd4-bedf-138a1655abc1
-- title:
--   Bcris: map t
-- statement:
--   The Bcris construction uses the map t property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CrystallinePeriods/Period.lean#L155-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CrystallinePeriods/Period.lean#L155-L159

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
variable {p R}

theorem Reformulated.AutPerF.Bcris.map_t (e : R ≃+* R) (he : Function.Injective (e : R →+* R)) :
    Bcris.map p (e : R →+* R) he (Bcris.t p R) =
      ((cyclotomicCharacter R p e : ℤ_[p]) : ℚ_[p]) • Bcris.t p R := by sorry

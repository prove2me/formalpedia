-- Prove2me | Theorems.hex_d3.hex_40.Thm_Reformulated_AutPerF_Bst_map_logFlat_eq_add
-- name    : Reformulated.AutPerF.Bst.map_logFlat_eq_add
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:24:49.880046+00:00
-- url     : https://prove2.me/theorems/d340b12f-8358-502c-8254-5cb3de50a0c1
-- title:
--   Bst: map log Flat eq add
-- statement:
--   The Bst construction uses the map log Flat eq add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CrystallinePeriods/Period.lean#L184-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CrystallinePeriods/Period.lean#L184-L189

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

theorem Reformulated.AutPerF.Bst.map_logFlat_eq_add (e : R ≃+* R) (he : Function.Injective (e : R →+* R))
    (ϖ : PFlat p R) :
    Bst.map p (e : R →+* R) he (Bst.logFlat ϖ) =
      Bst.logFlat ϖ + algebraMap (Bcris p R) _ ((ϖ.cocycle e : ℚ_[p]) • Bcris.t p R) := by sorry

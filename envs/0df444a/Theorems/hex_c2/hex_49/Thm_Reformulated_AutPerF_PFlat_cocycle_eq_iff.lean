-- Prove2me | Theorems.hex_c2.hex_49.Thm_Reformulated_AutPerF_PFlat_cocycle_eq_iff
-- name    : Reformulated.AutPerF.PFlat.cocycle_eq_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:05:44.785033+00:00
-- url     : https://prove2.me/theorems/c249c929-a955-502c-8f17-006e0a53affd
-- title:
--   PFlat: cocycle eq iff
-- statement:
--   The PFlat construction uses the cocycle eq iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CrystallinePeriods/Period.lean#L172-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CrystallinePeriods/Period.lean#L172-L175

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

theorem Reformulated.AutPerF.PFlat.cocycle_eq_iff (ϖ : PFlat p R) (e : R ≃+* R) (c : ℤ_[p]) :
    ϖ.cocycle e = c ↔ PFlat.map p (e : R →+* R) ϖ = ϖ.twist (padicPow (eps p R) c) := by sorry

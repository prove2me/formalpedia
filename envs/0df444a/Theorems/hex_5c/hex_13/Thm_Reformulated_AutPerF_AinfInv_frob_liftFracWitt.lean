-- Prove2me | Theorems.hex_5c.hex_13.Thm_Reformulated_AutPerF_AinfInv_frob_liftFracWitt
-- name    : Reformulated.AutPerF.AinfInv.frob_liftFracWitt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T11:11:01.505581+00:00
-- url     : https://prove2.me/theorems/5c13900a-f423-4d4c-8750-3854c1df9b49
-- title:
--   Ainf Inv: frob lift Frac Witt
-- statement:
--   The Ainf Inv construction uses the frob lift Frac Witt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CrystallinePeriods/Coefficients.lean#L52-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CrystallinePeriods/Coefficients.lean#L52-L59

import Mathlib
import Definitions.hex_20.hex_d4.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Section
import Definitions.hex_09.hex_ff.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_ExistsFactorialMulEqPow
import Definitions.hex_b8.hex_8b.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Coefficients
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
universe u v w
variable (p : ℕ) [Fact p.Prime]
variable {R : Type u} [CommRing R] [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
variable {S : Type v} [CommRing S] [Fact ¬IsUnit (p : S)] [IsAdicComplete (span {(p : S)}) S]
variable {k : Type w} [Field k] [CharP k p] [PerfectRing k p]
variable {p}

theorem Reformulated.AutPerF.AinfInv.frob_liftFracWitt (g : WittVector p k →+* R)
    (x : FractionRing (WittVector p k)) :
    AinfInv.frob p R (AinfInv.liftFracWitt p g x) =
      AinfInv.liftFracWitt p g (WittVector.FractionRing.frobenius p k x) := by sorry

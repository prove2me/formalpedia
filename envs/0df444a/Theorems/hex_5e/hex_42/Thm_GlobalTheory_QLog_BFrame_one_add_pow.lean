-- Prove2me | Theorems.hex_5e.hex_42.Thm_GlobalTheory_QLog_BFrame_one_add_pow
-- name    : GlobalTheory.QLog.BFrame.one_add_pow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T06:56:11.396048+00:00
-- url     : https://prove2.me/theorems/5e423d71-449a-5e28-8989-72cc637d9396
-- title:
--   BFrame: one add pow
-- statement:
--   The BFrame construction uses the one add pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusXiEqPMulUnit.lean#L20-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusXiEqPMulUnit.lean#L20-L27

import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_99.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusXiEqPMulUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
noncomputable section
open GlobalTheory GlobalTheory.QLog GlobalTheory.QLog.BFrame
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (Ideal.span {(p : O)}) O]

theorem GlobalTheory.QLog.BFrame.one_add_pow {ε : PreTilt O p} (F : BFrame ε) (i : ℕ) :
    (1 + (p : F.B) * F.τ) ^ i = 1 + (i : F.B) * ((p : F.B) * F.τ) := by sorry

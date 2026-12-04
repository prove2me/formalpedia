-- Prove2me | Theorems.hex_5e.hex_f2.Thm_GlobalTheory_QLog_Chart_dUnit_ev_of_two
-- name    : GlobalTheory.QLog.Chart.dUnit_ev_of_two
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T06:52:05.885646+00:00
-- url     : https://prove2.me/theorems/5ef202dd-d59d-5e62-b4e9-1aee12a9299d
-- title:
--   Chart: d Unit ev of two
-- statement:
--   The Chart construction uses the d Unit ev of two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DlogEqSumLinearCoefficientsFormExplicit.lean#L64-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DlogEqSumLinearCoefficientsFormExplicit.lean#L64-L91

import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_38.hex_01.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FormalExpMulFormalExpNeg
import Definitions.hex_a0.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DlogEqSumLinearCoefficientsFormExplicit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat GlobalTheory.FormalCalc
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.QLog GlobalTheory.QLog.Chart
open GlobalTheory.PDiv
variable {p : ℕ} {O : Type} [CommRing O] {G : PDivGroup p O} {d : ℕ}
variable (c : _root_.GlobalTheory.QLog.Chart G d)

theorem GlobalTheory.QLog.Chart.dUnit_ev_of_two (n : ℕ) (f : MvPowerSeries (Fin d) O)
    (hf : ∀ α : Fin d →₀ ℕ, α.degree ≤ 1 → coeff α f = 0) : dUnit O (c.ev n f) = 0 := by sorry

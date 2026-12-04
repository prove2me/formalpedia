-- Prove2me | Theorems.hex_bf.hex_a9.Thm_P2M_GlobalTheory_QLog_Chart_dlog_eq_sum_lin__0974de8b1fd5
-- name    : P2M_GlobalTheory_QLog_Chart_dlog_eq_sum_lin__0974de8b1fd5
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:42:41.565365+00:00
-- url     : https://prove2.me/theorems/bfa94329-87e4-5565-8905-380badd636d1
-- title:
--   P2 M Global Theory QLog Chart dlog eq sum lin  0974de8b1fd5: P2 M Global Theory QLog Chart dlog eq sum lin  0974de8b1fd5
-- statement:
--   The P2 M Global Theory QLog Chart dlog eq sum lin  0974de8b1fd5 construction uses the P2 M Global Theory QLog Chart dlog eq sum lin  0974de8b1fd5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DlogEqSumLinearCoefficientsFormExplicit.lean#L153-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DlogEqSumLinearCoefficientsFormExplicit.lean#L153-L154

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

theorem P2M_GlobalTheory_QLog_Chart_dlog_eq_sum_lin__0974de8b1fd5 : ∀ (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] (G : PDivGroup p O) (d : ℕ) (c : QLog.Chart G d) (χ : G.dual.Tate) (u : MvPowerSeries (Fin d) O), constantCoeff u = 1 → (∀ n, c.ev n u = charElem χ n) → dlog G χ = ∑ i, lin u i • c.form i := by sorry

alias «GlobalTheory».«QLog».«Chart».«dlog_eq_sum_lin'» := P2M_GlobalTheory_QLog_Chart_dlog_eq_sum_lin__0974de8b1fd5

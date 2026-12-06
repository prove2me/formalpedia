-- Prove2me | Theorems.hex_9c.hex_f1.Thm_P2M_GlobalTheory_T_exists_charSeries__e321cac3a516
-- name    : P2M_GlobalTheory_T_exists_charSeries__e321cac3a516
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:50:53.651867+00:00
-- url     : https://prove2.me/theorems/9cf1d750-ff40-50a8-8293-bef91668347a
-- title:
--   P2 M Global Theory T exists char Series  e321cac3a516: P2 M Global Theory T exists char Series  e321cac3a516
-- statement:
--   The P2 M Global Theory T exists char Series  e321cac3a516 construction uses the P2 M Global Theory T exists char Series  e321cac3a516 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCharSeriesStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCharSeriesStatement.lean#L7-L8

import Mathlib
import Definitions.hex_d8.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCharSeries
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_38.hex_01.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FormalExpMulFormalExpNeg
import Definitions.hex_51.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCharSeriesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat GlobalTheory.FormalCalc
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_charSeries__e321cac3a516 : ∀ (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] (G : PDivGroup p O) (d : ℕ) (c : QLog.Chart G d) (χ : G.dual.Tate), ∃ u : MvPowerSeries (Fin d) O, constantCoeff u = 1 ∧ ∀ n, c.ev n u = charElem χ n := by sorry

alias «GlobalTheory».«T».«exists_charSeries'» := P2M_GlobalTheory_T_exists_charSeries__e321cac3a516

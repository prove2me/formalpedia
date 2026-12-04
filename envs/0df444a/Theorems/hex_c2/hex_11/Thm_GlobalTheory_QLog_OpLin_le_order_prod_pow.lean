-- Prove2me | Theorems.hex_c2.hex_11.Thm_GlobalTheory_QLog_OpLin_le_order_prod_pow
-- name    : GlobalTheory.QLog.OpLin.le_order_prod_pow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T06:56:00.998272+00:00
-- url     : https://prove2.me/theorems/c211281b-1bd2-5a49-9166-1174a21bdd69
-- title:
--   Op Lin: le order prod pow
-- statement:
--   The Op Lin construction uses the le order prod pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffFormalGroupLawEvalPointsOfDegreeLeOne.lean#L37-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffFormalGroupLawEvalPointsOfDegreeLeOne.lean#L37-L42

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_3c.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffFormalGroupLawEvalPointsOfDegreeLeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog
open GlobalTheory GlobalTheory.QLog GlobalTheory.QLog.OpLin
variable {R : Type} [CommRing R]

theorem GlobalTheory.QLog.OpLin.le_order_prod_pow {σ τ : Type} {a : σ → MvPowerSeries τ R}
    (ha : ∀ s, constantCoeff (a s) = 0) (D : σ →₀ ℕ) :
    (D.degree : ℕ∞) ≤ (D.prod fun s e => a s ^ e).order := by sorry

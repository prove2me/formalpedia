-- Prove2me | Theorems.hex_b4.hex_79.Thm_P2M_GlobalTheory_QLog_Chart_ev__eval_162d536ec5c6
-- name    : P2M_GlobalTheory_QLog_Chart_ev__eval_162d536ec5c6
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:10:52.138774+00:00
-- url     : https://prove2.me/theorems/b479c641-8333-5e1d-82f0-7d89a0dc4950
-- title:
--   P2 M Global Theory QLog Chart ev  eval 162d536ec5c6: P2 M Global Theory QLog Chart ev  eval 162d536ec5c6
-- statement:
--   The P2 M Global Theory QLog Chart ev  eval 162d536ec5c6 construction uses the P2 M Global Theory QLog Chart ev  eval 162d536ec5c6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalChartEvalSquareProperties.lean#L24-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalChartEvalSquareProperties.lean#L24-L68

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_4b.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicContinuousEvaluationExistsUniqueSubstNatura
import Definitions.hex_b4.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdicCompleteOfFiniteProjectiveAlgebraStatement
import Definitions.hex_fa.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalChartEvalSquareProperties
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
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup
open GlobalTheory GlobalTheory.QLog GlobalTheory.QLog.Chart

theorem P2M_GlobalTheory_QLog_Chart_ev__eval_162d536ec5c6 : ∀ (p : ℕ) (O : Type) [CommRing O] [IsAdicComplete (Ideal.span {(p : O)}) O]
    (G : PDivGroup p O) (d : ℕ) (c : QLog.Chart G d), ∀ n f,
    c.ev₂ n (inL f) = c.ev n f ⊗ₜ[O] 1 ∧ c.ev₂ n (inR f) = 1 ⊗ₜ[O] c.ev n f ∧
    c.ev₂ n (subst c.μ f) = Coalgebra.comul (R := O) (c.ev n f) ∧
    c.ev₂ n (cob1 c.μ f) = cobOne O (G.A n) (c.ev n f) := by sorry

alias «GlobalTheory».«QLog».«Chart».«ev₂_eval» := P2M_GlobalTheory_QLog_Chart_ev__eval_162d536ec5c6

-- Prove2me | Theorems.hex_8d.hex_ab.Thm_GlobalTheory_CxForm_SmoothCoef_contDiffOn_coef
-- name    : GlobalTheory.CxForm.SmoothCoef.contDiffOn_coef
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:01:49.46922+00:00
-- url     : https://prove2.me/theorems/8dab8c3b-5ec7-5485-b9f3-a1f55ce2cb9e
-- title:
--   Smooth Coef: cont Diff On coef
-- statement:
--   The Smooth Coef construction uses the cont Diff On coef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffOnCoefficientsDelOperatorDbarOperator.lean#L23-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffOnCoefficientsDelOperatorDbarOperator.lean#L23-L34

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_d9.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnCoefficientsDelOperatorDbarOperator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CxForm GlobalTheory.GoodMetric
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff ComplexConjugate Topology
set_option autoImplicit false
open GlobalTheory GlobalTheory.CxForm GlobalTheory.CxForm.SmoothCoef

theorem GlobalTheory.CxForm.SmoothCoef.contDiffOn_coef : ∀ (n : ℕ) (s : Set (V n)) (F : V n → Alt n), IsOpen s →
    (∀ S, ContDiffOn ℝ ∞ (fun v => (bas n).repr (F v) S) s) →
    ∀ S, ContDiffOn ℝ ∞ (fun v => (bas n).repr (delAt F v) S) s ∧
      ContDiffOn ℝ ∞ (fun v => (bas n).repr (dbarAt F v) S) s := by sorry

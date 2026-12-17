-- Prove2me | Theorems.hex_d8.hex_2d.Thm_GlobalTheory_CxForm_coefwise_const_smul_of
-- name    : GlobalTheory.CxForm.coefwise_const_smul_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:02:38.816438+00:00
-- url     : https://prove2.me/theorems/d82dffe6-cba7-5df6-b4f8-8b1292ad2c3e
-- title:
--   Cx Form: coefwise const smul of
-- statement:
--   The Cx Form construction uses the coefwise const smul of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DelOperatorAtDbarOperatorAtLinearLocal.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DelOperatorAtDbarOperatorAtLinearLocal.lean#L19-L22

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_f4.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DelOperatorAtDbarOperatorAtLinearLocal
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
noncomputable section
open GlobalTheory GlobalTheory.CxForm
variable {n : ℕ}

theorem GlobalTheory.CxForm.coefwise_const_smul_of {T : (V n → ℂ) → ℂ} {F : V n → Alt n} (c : ℂ)
    (h : ∀ S, T (fun x => c • (bas n).repr (F x) S) = c • T (fun x => (bas n).repr (F x) S)) :
    coefwise T (fun x => c • F x) = c • coefwise T F := by sorry

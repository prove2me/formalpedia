-- Prove2me | Theorems.hex_8b.hex_46.Thm_GlobalTheory_T_holomorphicDelOperatorAt_sum_smul_leibniz
-- name    : GlobalTheory.T.holomorphicDelOperatorAt_sum_smul_leibniz
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T19:24:18.936861+00:00
-- url     : https://prove2.me/theorems/8b463439-1012-59c3-b3b8-f19383708e3f
-- title:
--   T: holomorphic Del Operator At sum smul leibniz
-- statement:
--   The T construction uses the holomorphic Del Operator At sum smul leibniz property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicDelOperatorAtSumSmulLeibnizStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicDelOperatorAtSumSmulLeibnizStatement.lean#L11-L12

import Mathlib
import Definitions.hex_f7.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicDelOperatorAtSumSmulLeibniz
import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_7d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedFormsMulClosed
import Definitions.hex_54.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DelAtEqSumDOne
import Definitions.hex_6c.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicDelOperatorAtSumSmulLeibnizStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Matrix MeasureTheory Filter Topology
open GlobalTheory.HermFrame
open scoped ComplexOrder ContDiff ComplexConjugate
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.holomorphicDelOperatorAt_sum_smul_leibniz : ∀ {n : ℕ} {ι : Type} [Fintype ι] {v : ReciprocityTheory.L2DbarEstimates.V n} (g : ι → ReciprocityTheory.L2DbarEstimates.V n → ℂ) (Q : ι → ReciprocityTheory.L2DbarEstimates.V n → GlobalTheory.CxForm.Alt n), (∀ k, DifferentiableAt ℝ (g k) v) → (∀ k S, DifferentiableAt ℝ (fun w => (GlobalTheory.CxForm.bas n).repr (Q k w) S) v) → GlobalTheory.CxForm.delAt (fun w => ∑ k, g k w • Q k w) v = ∑ k, (GlobalTheory.CxForm.DelForm.dOne (g k) v * Q k v + g k v • GlobalTheory.CxForm.delAt (Q k) v) := by sorry

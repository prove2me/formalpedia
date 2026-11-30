-- Prove2me | Theorems.hex_48.hex_c8.Thm_OAI_Algorithms_SubexponentialSAT_SqrtLog_CodeSearchProgram_graphCounts_eval
-- name    : OAI.Algorithms.SubexponentialSAT.SqrtLog.CodeSearchProgram.graphCounts_eval
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-10-29T23:58:08.113076+00:00
-- url     : https://prove2.me/theorems/48c831a6-7ac5-481a-ab9f-7d4e352044de
-- title:
--   OAI.Algorithms.SubexponentialSAT.SqrtLog.CodeSearchProgram.graphCounts_eval: intermediate lemma from OpenAI, The Exponential Time Hypothesis is False
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.exact_count_and_sat`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *The Exponential Time Hypothesis is False*, OpenAI Math Release, October 25, 2026, result family 378, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.Algorithms.SubexponentialSAT.SqrtLog.CodeSearchProgram.graphCounts_eval` of [lean/OAI/Algorithms/SubexponentialSAT/SqrtLog/CodeSearchProgramGraphCounts.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Algorithms/SubexponentialSAT/SqrtLog/CodeSearchProgramGraphCounts.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.Algorithms.SubexponentialSAT.SqrtLog.CodeSearchProgram`, with `open SubexponentialSAT.BitProgram SubexponentialSAT.StructuredCalls SubexponentialSAT.Subexp`, `open scoped BigOperators`):
--
--   ```lean
--   theorem graphCounts_eval {r D : ℕ} (s : Fin D → Cayley.Cube r) (a : Cayley.Cube r)
--       (regs : Fin 8 → Bool) (qbits Dbits : List Bool) :
--       ∃ (n : ℕ) (next : ScanState), n + 1 ≤ graphCountsBudget D r ∧
--         Eval graphCountsCommand n (extendPairState (matrixInput s a regs) qbits Dbits) next ∧
--         next.regs 7 = decide (a ≠ 0) ∧
--         next.stacks 9 = List.replicate (WalshExistence.parityWeight s a) true ∧
--         next.stacks 16 = qbits ∧ next.stacks 17 = Dbits
--   ```
--
--   **Definitions.** The statement is written with `OAI.Algorithms.SubexponentialSAT.StructuredProgram.State` (definitions bundle `OAIQ081S000` of this split); `OAI.Algorithms.SubexponentialSAT.SqrtLog.Cayley.Cube` (definitions bundle `OAIQ081S005` of this split); `OAI.Algorithms.SubexponentialSAT.SqrtLog.CodeSearchProgram.graphCountsBudget` (definitions bundle `OAIQ081S006` of this split); `OAI.Algorithms.SubexponentialSAT.StructuredCalls.Eval` (definitions bundle `OAIQ081S023` of this split); `OAI.Algorithms.SubexponentialSAT.SqrtLog.WalshExistence.parityWeight` (definitions bundle `OAIQ081S029` of this split); `OAI.Algorithms.SubexponentialSAT.SqrtLog.CodeSearchProgram.ScanState` and `OAI.Algorithms.SubexponentialSAT.SqrtLog.CodeSearchProgram.matrixInput` (definitions bundle `OAIQ081S050` of this split); `OAI.Algorithms.SubexponentialSAT.SqrtLog.CodeSearchProgram.graphCountsCommand` (definitions bundle `OAIQ081S069` of this split); `OAI.Algorithms.SubexponentialSAT.SqrtLog.CodeSearchProgram.extendPairState` (definitions bundle `OAIQ081S084` of this split).
--
--   **Used by.** The proof of `OAI.Algorithms.SubexponentialSAT.SqrtLog.CodeSearchProgram.graphWord_eval` of this split imports it.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False, OpenAI Math Release, October 25, 2026, https://github.com/openai/math (result family 378; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Algorithms/SubexponentialSAT/SqrtLog/CodeSearchProgramGraphCounts.lean (declaration OAI.Algorithms.SubexponentialSAT.SqrtLog.CodeSearchProgram.graphCounts_eval)

import Mathlib
import Definitions.hex_63.hex_f3.Def_OAIQ081S084

section

attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.SqrtLog.CodeSearchProgram.instDecidableGraphWordRejects _root_.OAI.Algorithms.SubexponentialSAT.SqrtLog.IrreducibleSearch.primeThree _root_.OAI.Algorithms.SubexponentialSAT.SqrtLog.RingCore.primeThree
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

namespace SubexponentialSAT.SqrtLog.CodeSearchProgram
open SubexponentialSAT.BitProgram SubexponentialSAT.StructuredCalls SubexponentialSAT.Subexp
open scoped BigOperators

theorem graphCounts_eval {r D : ℕ} (s : Fin D → Cayley.Cube r) (a : Cayley.Cube r)
    (regs : Fin 8 → Bool) (qbits Dbits : List Bool) :
    ∃ (n : ℕ) (next : ScanState), n + 1 ≤ graphCountsBudget D r ∧
      Eval graphCountsCommand n (extendPairState (matrixInput s a regs) qbits Dbits) next ∧
      next.regs 7 = decide (a ≠ 0) ∧
      next.stacks 9 = List.replicate (WalshExistence.parityWeight s a) true ∧
      next.stacks 16 = qbits ∧ next.stacks 17 = Dbits := by
  sorry

end SubexponentialSAT.SqrtLog.CodeSearchProgram

end OAI.Algorithms
end

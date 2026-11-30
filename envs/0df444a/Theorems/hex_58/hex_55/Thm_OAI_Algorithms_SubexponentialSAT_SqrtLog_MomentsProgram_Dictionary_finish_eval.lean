-- Prove2me | Theorems.hex_58.hex_55.Thm_OAI_Algorithms_SubexponentialSAT_SqrtLog_MomentsProgram_Dictionary_finish_eval
-- name    : OAI.Algorithms.SubexponentialSAT.SqrtLog.MomentsProgram.Dictionary.finish_eval
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-10-30T00:11:38.596135+00:00
-- url     : https://prove2.me/theorems/58558a56-a0f2-45fc-b6e4-bd633e46cfcf
-- title:
--   OAI.Algorithms.SubexponentialSAT.SqrtLog.MomentsProgram.Dictionary.finish_eval: intermediate lemma from OpenAI, The Exponential Time Hypothesis is False
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.exact_count_and_sat`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *The Exponential Time Hypothesis is False*, OpenAI Math Release, October 25, 2026, result family 378, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.Algorithms.SubexponentialSAT.SqrtLog.MomentsProgram.Dictionary.finish_eval` of [lean/OAI/Algorithms/SubexponentialSAT/SqrtLog/MomentsProgramDictionaryFinish.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Algorithms/SubexponentialSAT/SqrtLog/MomentsProgramDictionaryFinish.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.Algorithms.SubexponentialSAT.SqrtLog.MomentsProgram.Dictionary`, with `open SubexponentialSAT.BitProgram SubexponentialSAT.StructuredCalls SubexponentialSAT.StackRoutines`):
--
--   ```lean
--   theorem finish_eval (regs : Fin 8 → Bool) (a : Tape)
--       (entries : List (List Bool × List Bool)) (query coeff : List Bool)
--       (hd : a.dict = Squarefree.Program.rawEntries entries) (hq : a.query = query.reverse)
--       (ho : a.out = coeff) (hc : a.combined = []) (hr : a.result = []) :
--       ∃ n ≤ finishBudget entries query coeff a.remain, ∃ rr,
--         Eval finish n (machine regs a)
--           (machine rr { a with dict := updatedBytes entries query coeff, query := [], remain := [], out := [], combined := [], result := [] })
--   ```
--
--   **Definitions.** The statement is written with `OAI.Algorithms.SubexponentialSAT.SqrtLog.MomentsProgram.Dictionary.Tape` (definitions bundle `OAIQ081S016` of this split); `OAI.Algorithms.SubexponentialSAT.StructuredCalls.Eval` (definitions bundle `OAIQ081S023` of this split); `OAI.Algorithms.SubexponentialSAT.SqrtLog.MomentsProgram.Dictionary.finishBudget`, `OAI.Algorithms.SubexponentialSAT.SqrtLog.MomentsProgram.Dictionary.updatedBytes` and `OAI.Algorithms.SubexponentialSAT.SqrtLog.Squarefree.Program.rawEntries` (definitions bundle `OAIQ081S030` of this split); `OAI.Algorithms.SubexponentialSAT.SqrtLog.MomentsProgram.Dictionary.finish` (definitions bundle `OAIQ081S077` of this split); `OAI.Algorithms.SubexponentialSAT.SqrtLog.MomentsProgram.Dictionary.machine` (definitions bundle `OAIQ081S110` of this split).
--
--   **Used by.** The proofs of `OAI.Algorithms.SubexponentialSAT.SqrtLog.MomentsProgram.Dictionary.insert_code_eval` and `OAI.Algorithms.SubexponentialSAT.SqrtLog.MomentsProgram.Dictionary.insert_hit_eval` of this split import it.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False, OpenAI Math Release, October 25, 2026, https://github.com/openai/math (result family 378; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Algorithms/SubexponentialSAT/SqrtLog/MomentsProgramDictionaryFinish.lean (declaration OAI.Algorithms.SubexponentialSAT.SqrtLog.MomentsProgram.Dictionary.finish_eval)

import Mathlib
import Definitions.hex_9e.hex_22.Def_OAIQ081S110

section

attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.SqrtLog.IrreducibleSearch.primeThree _root_.OAI.Algorithms.SubexponentialSAT.SqrtLog.RingCore.primeThree
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

namespace SubexponentialSAT.SqrtLog.MomentsProgram.Dictionary
open SubexponentialSAT.BitProgram SubexponentialSAT.StructuredCalls SubexponentialSAT.StackRoutines

theorem finish_eval (regs : Fin 8 → Bool) (a : Tape)
    (entries : List (List Bool × List Bool)) (query coeff : List Bool)
    (hd : a.dict = Squarefree.Program.rawEntries entries) (hq : a.query = query.reverse)
    (ho : a.out = coeff) (hc : a.combined = []) (hr : a.result = []) :
    ∃ n ≤ finishBudget entries query coeff a.remain, ∃ rr,
      Eval finish n (machine regs a)
        (machine rr { a with dict := updatedBytes entries query coeff, query := [], remain := [], out := [], combined := [], result := [] }) := by
  sorry

end SubexponentialSAT.SqrtLog.MomentsProgram.Dictionary

end OAI.Algorithms
end

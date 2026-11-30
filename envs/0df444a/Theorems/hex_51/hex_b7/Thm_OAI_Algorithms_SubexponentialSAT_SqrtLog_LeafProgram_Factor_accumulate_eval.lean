-- Prove2me | Theorems.hex_51.hex_b7.Thm_OAI_Algorithms_SubexponentialSAT_SqrtLog_LeafProgram_Factor_accumulate_eval
-- name    : OAI.Algorithms.SubexponentialSAT.SqrtLog.LeafProgram.Factor.accumulate_eval
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-10-30T01:03:40.99944+00:00
-- url     : https://prove2.me/theorems/51b77a66-a2cd-4035-ad9d-11f95990b1b5
-- title:
--   OAI.Algorithms.SubexponentialSAT.SqrtLog.LeafProgram.Factor.accumulate_eval: intermediate lemma from OpenAI, The Exponential Time Hypothesis is False
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.exact_count_and_sat`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *The Exponential Time Hypothesis is False*, OpenAI Math Release, October 25, 2026, result family 378, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.Algorithms.SubexponentialSAT.SqrtLog.LeafProgram.Factor.accumulate_eval` of [lean/OAI/Algorithms/SubexponentialSAT/SqrtLog/LeafProgramFactorArithmetic.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Algorithms/SubexponentialSAT/SqrtLog/LeafProgramFactorArithmetic.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.Algorithms.SubexponentialSAT.SqrtLog.LeafProgram.Factor`, with `open SubexponentialSAT BitProgram StructuredCalls SubexpLiftRing SubexpQuarticRing`, `open HashCircuitProgram.Native`):
--
--   ```lean
--   theorem accumulate_eval (p t : ℕ) [Fact p.Prime]
--       (M : SubexpPreparedQuartic.Modulus p t) (cache : RingProgram.ScalarCache p t)
--       (hz : BinaryArithmetic.toNat cache.zero.val < p^t) {n d : ℕ}
--       (table : Fin d → Fin d → Fin d → Word (baseWidth p t))
--       (degree width : List Bool) (hd : degree.length = d) (hw : width.length = baseWidth p t)
--       (u J : ℕ) (seed factor : List (MomentsProgram.Product.Entry n (baseWidth p t) d))
--       (a : Data)
--       (hlo : lowReady a (MomentsProgram.Product.idle M.bits width cache.zero.val
--         (RingTriple.tableEncoding table) degree (List.replicate u true) (List.replicate J true)))
--       (hseed : a.stacks 151 = MomentsProgram.Product.bytes seed)
--       (hfactor : a.stacks 67 = MomentsProgram.Product.bytes factor)
--       (h61 : a.stacks 61 = []) (h70 : a.stacks 70 = []) (h159 : a.stacks 159 = []) :
--       let result := MomentsProgram.Product.run p t M cache table u J seed factor []
--       ∃ k b, k ≤ 18*(MomentsProgram.Product.bytes seed).length+
--           20*(MomentsProgram.Product.bytes factor).length+18*(MomentsProgram.Product.bytes result).length+
--           MomentsProgram.Product.work p t M cache table u J seed factor []+54 ∧
--         Eval accumulate k a b ∧
--         b.stacks = Function.update (Function.update a.stacks 67 []) 151 (MomentsProgram.Product.bytes result)
--   ```
--
--   **Definitions.** The statement is written with `OAI.Algorithms.SubexponentialSAT.StructuredCalls.State` and `OAI.Algorithms.SubexponentialSAT.StructuredProgram.State` (definitions bundle `OAIQ081S000` of this split); `OAI.Algorithms.SubexponentialSAT.SubexpQuarticRing.Word` (definitions bundle `OAIQ081S001` of this split); `OAI.Algorithms.SubexponentialSAT.SubexpLiftRing.baseWidth` (definitions bundle `OAIQ081S002` of this split); `OAI.Algorithms.SubexponentialSAT.StructuredCalls.Eval` (definitions bundle `OAIQ081S023` of this split); `OAI.Algorithms.SubexponentialSAT.SubexpPreparedQuartic.Modulus` (definitions bundle `OAIQ081S024` of this split); `OAI.Algorithms.SubexponentialSAT.SqrtLog.MomentsProgram.Product.idle` (definitions bundle `OAIQ081S032` of this split); `OAI.Algorithms.SubexponentialSAT.SqrtLog.RingProgram.ScalarCache` (definitions bundle `OAIQ081S048` of this split); `OAI.Algorithms.SubexponentialSAT.SqrtLog.RingTriple.tableEncoding` (definitions bundle `OAIQ081S101` of this split); `OAI.Algorithms.SubexponentialSAT.SqrtLog.LeafProgram.Factor.Data`, `OAI.Algorithms.SubexponentialSAT.SqrtLog.LeafProgram.Factor.accumulate` and `OAI.Algorithms.SubexponentialSAT.SqrtLog.LeafProgram.Factor.lowReady` (definitions bundle `OAIQ081S109` of this split); `OAI.Algorithms.SubexponentialSAT.SqrtLog.MomentsProgram.Product.Entry` and `OAI.Algorithms.SubexponentialSAT.SqrtLog.MomentsProgram.Product.bytes` (definitions bundle `OAIQ081S118` of this split); `OAI.Algorithms.SubexponentialSAT.SqrtLog.MomentsProgram.Product.run` and `OAI.Algorithms.SubexponentialSAT.SqrtLog.MomentsProgram.Product.work` (definitions bundle `OAIQ081S139` of this split); `OAI.Algorithms.SubexponentialSAT.BinaryArithmetic.toNat` (the published bundle `Def_SubexponentialSAT`).
--
--   **Used by.** The proofs of `OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.FactorProductSpace.accumulate_run_space` and `OAI.Algorithms.SubexponentialSAT.SqrtLog.LeafProgram.Factor.marked_tail_eval` of this split import it.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False, OpenAI Math Release, October 25, 2026, https://github.com/openai/math (result family 378; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Algorithms/SubexponentialSAT/SqrtLog/LeafProgramFactorArithmetic.lean (declaration OAI.Algorithms.SubexponentialSAT.SqrtLog.LeafProgram.Factor.accumulate_eval)

import Mathlib
import Definitions.hex_a8.hex_e7.Def_SubexponentialSAT
import Definitions.hex_ea.hex_4b.Def_OAIQ081S109
import Definitions.hex_d4.hex_bd.Def_OAIQ081S139

section

attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.SqrtLog.IrreducibleSearch.primeThree _root_.OAI.Algorithms.SubexponentialSAT.SqrtLog.RingCore.primeThree
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

namespace SubexponentialSAT.SqrtLog.LeafProgram.Factor
open SubexponentialSAT BitProgram StructuredCalls SubexpLiftRing SubexpQuarticRing
open HashCircuitProgram.Native

theorem accumulate_eval (p t : ℕ) [Fact p.Prime]
    (M : SubexpPreparedQuartic.Modulus p t) (cache : RingProgram.ScalarCache p t)
    (hz : BinaryArithmetic.toNat cache.zero.val < p^t) {n d : ℕ}
    (table : Fin d → Fin d → Fin d → Word (baseWidth p t))
    (degree width : List Bool) (hd : degree.length = d) (hw : width.length = baseWidth p t)
    (u J : ℕ) (seed factor : List (MomentsProgram.Product.Entry n (baseWidth p t) d))
    (a : Data)
    (hlo : lowReady a (MomentsProgram.Product.idle M.bits width cache.zero.val
      (RingTriple.tableEncoding table) degree (List.replicate u true) (List.replicate J true)))
    (hseed : a.stacks 151 = MomentsProgram.Product.bytes seed)
    (hfactor : a.stacks 67 = MomentsProgram.Product.bytes factor)
    (h61 : a.stacks 61 = []) (h70 : a.stacks 70 = []) (h159 : a.stacks 159 = []) :
    let result := MomentsProgram.Product.run p t M cache table u J seed factor []
    ∃ k b, k ≤ 18*(MomentsProgram.Product.bytes seed).length+
        20*(MomentsProgram.Product.bytes factor).length+18*(MomentsProgram.Product.bytes result).length+
        MomentsProgram.Product.work p t M cache table u J seed factor []+54 ∧
      Eval accumulate k a b ∧
      b.stacks = Function.update (Function.update a.stacks 67 []) 151 (MomentsProgram.Product.bytes result) := by
  sorry

end SubexponentialSAT.SqrtLog.LeafProgram.Factor

end OAI.Algorithms
end

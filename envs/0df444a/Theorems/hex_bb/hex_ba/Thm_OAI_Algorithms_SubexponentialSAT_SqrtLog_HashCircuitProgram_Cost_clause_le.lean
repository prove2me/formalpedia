-- Prove2me | Theorems.hex_bb.hex_ba.Thm_OAI_Algorithms_SubexponentialSAT_SqrtLog_HashCircuitProgram_Cost_clause_le
-- name    : OAI.Algorithms.SubexponentialSAT.SqrtLog.HashCircuitProgram.Cost.clause_le
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-10-30T00:50:30.39904+00:00
-- url     : https://prove2.me/theorems/bbba29e4-f454-4853-88aa-cb5bb2405692
-- title:
--   OAI.Algorithms.SubexponentialSAT.SqrtLog.HashCircuitProgram.Cost.clause_le: intermediate lemma from OpenAI, The Exponential Time Hypothesis is False
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.exact_count_and_sat`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *The Exponential Time Hypothesis is False*, OpenAI Math Release, October 25, 2026, result family 378, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.Algorithms.SubexponentialSAT.SqrtLog.HashCircuitProgram.Cost.clause_le` of [lean/OAI/Algorithms/SubexponentialSAT/SqrtLog/HashCircuitProgramCost.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Algorithms/SubexponentialSAT/SqrtLog/HashCircuitProgramCost.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.Algorithms.SubexponentialSAT.SqrtLog.HashCircuitProgram.Cost`, with `open SubexponentialSAT.SubexpLiftRing SubexponentialSAT.SubexpQuarticRing`, `open MomentsProgram`, `open Native`, `open LeafProgram.NativeSemantics`):
--
--   ```lean
--   theorem clause_le (ls : List (SAT.Literal (Fin n))) (acc : List (Product.Entry n (baseWidth p t) d))
--       (ha : Good vars u J acc) :
--       DynamicFold.work Clause.literalBits (Clause.step p t M cache table minusOne one incidence u J)
--         (Clause.cost p t M cache table minusOne one incidence degree u J (entries incidence)) ls acc ≤
--         ls.length*(6*(2*n+1)+literalBound (baseWidth p t) d n u J S+7)
--   ```
--
--   **Definitions.** The statement is written with `OAI.Algorithms.SubexponentialSAT.SubexpQuarticRing.Word` (definitions bundle `OAIQ081S001` of this split); `OAI.Algorithms.SubexponentialSAT.SubexpLiftRing.baseWidth` (definitions bundle `OAIQ081S002` of this split); `OAI.Algorithms.SubexponentialSAT.SqrtLog.RingProgram.Code` (definitions bundle `OAIQ081S003` of this split); `OAI.Algorithms.SubexponentialSAT.SqrtLog.HashCircuitProgram.Cost.literalBound` and `OAI.Algorithms.SubexponentialSAT.SqrtLog.HashCircuitProgram.DynamicFold.work` (definitions bundle `OAIQ081S008` of this split); `OAI.Algorithms.SubexponentialSAT.SqrtLog.Squarefree.Sparse.supportUniverse` (definitions bundle `OAIQ081S009` of this split); `OAI.Algorithms.SubexponentialSAT.SubexpPreparedQuartic.Modulus` (definitions bundle `OAIQ081S024` of this split); `OAI.Algorithms.SubexponentialSAT.SqrtLog.RingProgram.ScalarCache` (definitions bundle `OAIQ081S048` of this split); `OAI.Algorithms.SubexponentialSAT.SqrtLog.HashCircuitProgram.Native.Clause.literalBits` (definitions bundle `OAIQ081S051` of this split); `OAI.Algorithms.SubexponentialSAT.SqrtLog.HashCircuitProgram.Cost.entries` and `OAI.Algorithms.SubexponentialSAT.SqrtLog.MomentsProgram.Product.Entry` (definitions bundle `OAIQ081S118` of this split); `OAI.Algorithms.SubexponentialSAT.SqrtLog.HashCircuitProgram.Native.Clause.cost` and `OAI.Algorithms.SubexponentialSAT.SqrtLog.HashCircuitProgram.Native.Clause.step` (definitions bundle `OAIQ081S139` of this split); `OAI.Algorithms.SubexponentialSAT.SqrtLog.LeafProgram.NativeSemantics.Good` (definitions bundle `OAIQ081S144` of this split); `OAI.Algorithms.SubexponentialSAT.SAT.Literal` (the published bundle `Def_SubexponentialSAT`).
--
--   **Used by.** The proofs of `OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.FactorEvaluationSpace.markedWork_polynomial` and `OAI.Algorithms.SubexponentialSAT.SqrtLog.HashCircuitProgram.Cost.row_le` of this split import it.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False, OpenAI Math Release, October 25, 2026, https://github.com/openai/math (result family 378; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Algorithms/SubexponentialSAT/SqrtLog/HashCircuitProgramCost.lean (declaration OAI.Algorithms.SubexponentialSAT.SqrtLog.HashCircuitProgram.Cost.clause_le)

import Mathlib
import Definitions.hex_a8.hex_e7.Def_SubexponentialSAT
import Definitions.hex_d4.hex_bd.Def_OAIQ081S139
import Definitions.hex_c8.hex_74.Def_OAIQ081S144

section

attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.SqrtLog.IrreducibleSearch.primeThree _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.FiniteFallback.literalFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Algorithms

namespace SubexponentialSAT.SqrtLog.HashCircuitProgram.Cost
open SubexponentialSAT.SubexpLiftRing SubexponentialSAT.SubexpQuarticRing
open MomentsProgram
open Native
open LeafProgram.NativeSemantics

variable {n B d u J S : ℕ} {vars : Finset (Fin n)}

variable (p t : ℕ) [Fact p.Prime] (M : SubexpPreparedQuartic.Modulus p t)
variable (cache : RingProgram.ScalarCache p t)
variable (table : Fin d → Fin d → Fin d → Word (baseWidth p t))
variable (hS : u*J*(Squarefree.Sparse.supportUniverse vars J).card ≤ S)

variable (minusOne : RingProgram.Code (Word (baseWidth p t)) d)
variable (one : List (Product.Entry n (baseWidth p t) d))
variable (incidence : Fin n → List (Product.Entry n (baseWidth p t) d))
variable (hone : Good vars u J one) (hi : ∀ v, Good vars u J (incidence v))
variable (degree : List Bool) (hd : degree.length = d)

include hS hone hi hd in
theorem clause_le (ls : List (SAT.Literal (Fin n))) (acc : List (Product.Entry n (baseWidth p t) d))
    (ha : Good vars u J acc) :
    DynamicFold.work Clause.literalBits (Clause.step p t M cache table minusOne one incidence u J)
      (Clause.cost p t M cache table minusOne one incidence degree u J (entries incidence)) ls acc ≤
      ls.length*(6*(2*n+1)+literalBound (baseWidth p t) d n u J S+7) := by
  sorry

end SubexponentialSAT.SqrtLog.HashCircuitProgram.Cost

end OAI.Algorithms
end

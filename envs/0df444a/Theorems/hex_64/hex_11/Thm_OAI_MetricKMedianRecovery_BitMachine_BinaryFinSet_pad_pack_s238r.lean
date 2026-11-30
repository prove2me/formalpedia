-- Prove2me | Theorems.hex_64.hex_11.Thm_OAI_MetricKMedianRecovery_BitMachine_BinaryFinSet_pad_pack_s238r
-- name    : OAI.MetricKMedianRecovery.BitMachine.BinaryFinSet.pad_pack_s238r
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-11T11:57:59.895615+00:00
-- url     : https://prove2.me/theorems/6411f6f2-d650-4ea2-b07d-0568b82b0b60
-- title:
--   OAI.MetricKMedianRecovery.BitMachine.BinaryFinSet.pad_pack_s238r: intermediate lemma from OpenAI, Single-Exponential Recovery and Bounded-Price Strictness for Metric k-Median
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.MetricKMedianRecovery.global_application`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Single-Exponential Recovery and Bounded-Price Strictness for Metric k-Median*, OpenAI Math Release, September 24, 2026, result family 125, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.MetricKMedianRecovery.BitMachine.BinaryFinSet.pad_pack` of [lean/OAI/Combinatorics/KMedianRecovery/Encoding/FinSets.lean](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Combinatorics/KMedianRecovery/Encoding/FinSets.lean) at commit adc7f12, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.MetricKMedianRecovery.BitMachine.BinaryFinSet`, with `open WordOperations WordList`):
--
--   ```lean
--   lemma pad_pack_s238r (F U : Finset (Fin n)) (k : ℕ) :
--       BinaryCompletionPad.run (WordList.encode [encode F,encode U,k.bits])=encode (Completion.Canonical.pad F U k)
--   ```
--
--   **Definitions.** The statement is written with `OAI.MetricKMedianRecovery.Completion.Canonical.pad` (definitions bundle `Q238L002` of this split); `OAI.MetricKMedianRecovery.BitMachine.WordList.encode` (definitions bundle `Q238L006` of this split); `OAI.MetricKMedianRecovery.BitMachine.BinaryFinSet.encode` (definitions bundle `Q238L017` of this split); `OAI.MetricKMedianRecovery.BitMachine.BinaryCompletionPad.run` (definitions bundle `Q238L034` of this split).
--
--   **Used by.** The proofs of `OAI.MetricKMedianRecovery.BitMachine.BinaryCompletionRealize.run_pack_s238r`, `OAI.MetricKMedianRecovery.BitMachine.BinaryGlobalOuter.fallback_bits_s238r` and `OAI.MetricKMedianRecovery.BitMachine.BinarySurplusPostprocess.localInput_pack_s238r` of this split import it.
-- source:
--   OpenAI, Single-Exponential Recovery and Bounded-Price Strictness for Metric k-Median, OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 125; paper: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Single-Exponential-Recovery-and-Bounded-Price-Strictness-for-Metric-k-Median-September-24-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Combinatorics/KMedianRecovery/Encoding/FinSets.lean (declaration OAI.MetricKMedianRecovery.BitMachine.BinaryFinSet.pad_pack)

import Mathlib
import Definitions.hex_77.hex_3c.Def_Q238L034

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MetricKMedianRecovery.BitMachine.BinaryFinSet
open WordOperations WordList
variable {n : ℕ}
lemma pad_pack_s238r (F U : Finset (Fin n)) (k : ℕ) :
    BinaryCompletionPad.run (WordList.encode [encode F,encode U,k.bits])=encode (Completion.Canonical.pad F U k) := by
  sorry
end MetricKMedianRecovery.BitMachine.BinaryFinSet

end OAI
end

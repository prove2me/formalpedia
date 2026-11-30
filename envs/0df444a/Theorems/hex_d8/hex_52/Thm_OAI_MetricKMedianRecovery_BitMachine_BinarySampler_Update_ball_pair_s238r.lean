-- Prove2me | Theorems.hex_d8.hex_52.Thm_OAI_MetricKMedianRecovery_BitMachine_BinarySampler_Update_ball_pair_s238r
-- name    : OAI.MetricKMedianRecovery.BitMachine.BinarySampler.Update.ball_pair_s238r
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-11T12:00:11.650405+00:00
-- url     : https://prove2.me/theorems/d852dbeb-c9a8-495c-8144-fd2bd3c62a75
-- title:
--   OAI.MetricKMedianRecovery.BitMachine.BinarySampler.Update.ball_pair_s238r: intermediate lemma from OpenAI, Single-Exponential Recovery and Bounded-Price Strictness for Metric k-Median
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.MetricKMedianRecovery.global_application`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Single-Exponential Recovery and Bounded-Price Strictness for Metric k-Median*, OpenAI Math Release, September 24, 2026, result family 125, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.MetricKMedianRecovery.BitMachine.BinarySampler.Update.ball_pair` of [lean/OAI/Combinatorics/KMedianRecovery/Sampling/SamplerUpdateParts.lean](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Combinatorics/KMedianRecovery/Sampling/SamplerUpdateParts.lean) at commit adc7f12, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.MetricKMedianRecovery.BitMachine.BinarySampler.Update`, with `open WordOperations WordList BinaryArithmetic`, `open BinaryOpeningPayment (field field_computes field_encode)`, `open Weights (actionField )`):
--
--   ```lean
--   lemma ball_pair_s238r (δ : Fin n→Fin n→ℚ) (D F S : Finset (Fin n)) (Δ P κ : ℚ) (m M E J : ℕ) (s : RationalSampling.State n)
--       (w : D) (e : Sampling.Entry M E J) (R : ℚ) (hr : RationalSampling.menuRadius δ D P κ m M E J s w e=some R) :
--       ball (pairBits (pairBits (config δ D F S Δ P κ m M E J,BinarySamplingState.optionBits (some s)),
--         RationalSampling.actionCode D M E J (Sum.inr (Sum.inr (w,e)))))=
--         BinaryFinSet.encode (F.filter (fun v=>δ w.val v≤R))
--   ```
--
--   **Definitions.** The statement is written with `OAI.MetricKMedianRecovery.RationalSampling.State` (definitions bundle `Q238L002` of this split); `OAI.MetricKMedianRecovery.Sampling.Entry` (definitions bundle `Q238L003` of this split); `OAI.MetricKMedianRecovery.RationalSampling.menuRadius` (definitions bundle `Q238L009` of this split); `OAI.MetricKMedianRecovery.BitMachine.BinaryFinSet.encode` (definitions bundle `Q238L017` of this split); `OAI.MetricKMedianRecovery.RationalSampling.actionCode` (definitions bundle `Q238L020` of this split); `OAI.MetricKMedianRecovery.BitMachine.BinarySampler.config` and `OAI.MetricKMedianRecovery.BitMachine.BinarySamplingState.optionBits` (definitions bundle `Q238L031` of this split); `OAI.MetricKMedianRecovery.BitMachine.BinarySampler.Update.ball` (definitions bundle `Q238L035` of this split); `OAI.MetricKMedianRecovery.pairBits` (the published bundle `Def_KMedianRecovery`).
--
--   **Used by.** The proof of `OAI.MetricKMedianRecovery.BitMachine.BinarySampler.Update.run_pair_s238r` of this split imports it.
-- source:
--   OpenAI, Single-Exponential Recovery and Bounded-Price Strictness for Metric k-Median, OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 125; paper: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Single-Exponential-Recovery-and-Bounded-Price-Strictness-for-Metric-k-Median-September-24-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Combinatorics/KMedianRecovery/Sampling/SamplerUpdateParts.lean (declaration OAI.MetricKMedianRecovery.BitMachine.BinarySampler.Update.ball_pair)

import Mathlib
import Definitions.hex_ba.hex_85.Def_KMedianRecovery
import Definitions.hex_39.hex_46.Def_Q238L031
import Definitions.hex_4a.hex_61.Def_Q238L035

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MetricKMedianRecovery.BitMachine.BinarySampler.Update
open WordOperations WordList BinaryArithmetic
open BinaryOpeningPayment (field field_computes field_encode)
open Weights (actionField )
attribute [local irreducible] BinaryMenu.radius WordList.filterWith Client.row
variable {n : ℕ}
lemma ball_pair_s238r (δ : Fin n→Fin n→ℚ) (D F S : Finset (Fin n)) (Δ P κ : ℚ) (m M E J : ℕ) (s : RationalSampling.State n)
    (w : D) (e : Sampling.Entry M E J) (R : ℚ) (hr : RationalSampling.menuRadius δ D P κ m M E J s w e=some R) :
    ball (pairBits (pairBits (config δ D F S Δ P κ m M E J,BinarySamplingState.optionBits (some s)),
      RationalSampling.actionCode D M E J (Sum.inr (Sum.inr (w,e)))))=
      BinaryFinSet.encode (F.filter (fun v=>δ w.val v≤R)) := by
  sorry
end MetricKMedianRecovery.BitMachine.BinarySampler.Update

end OAI
end

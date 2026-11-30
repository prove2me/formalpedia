-- Prove2me | Theorems.hex_75.hex_21.Thm_OAI_MetricKMedianRecovery_BitMachine_BinaryGlobalRounding_rounded_program_s238r
-- name    : OAI.MetricKMedianRecovery.BitMachine.BinaryGlobalRounding.rounded_program_s238r
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-11T12:20:21.670836+00:00
-- url     : https://prove2.me/theorems/7521f51b-01c8-4740-a6c9-a373f4df57f9
-- title:
--   OAI.MetricKMedianRecovery.BitMachine.BinaryGlobalRounding.rounded_program_s238r: intermediate lemma from OpenAI, Single-Exponential Recovery and Bounded-Price Strictness for Metric k-Median
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.MetricKMedianRecovery.global_application`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Single-Exponential Recovery and Bounded-Price Strictness for Metric k-Median*, OpenAI Math Release, September 24, 2026, result family 125, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.MetricKMedianRecovery.BitMachine.BinaryGlobalRounding.rounded_program` of [lean/OAI/Combinatorics/KMedianRecovery/Algorithms/GlobalRoundMetric.lean](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Combinatorics/KMedianRecovery/Algorithms/GlobalRoundMetric.lean) at commit adc7f12, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.MetricKMedianRecovery.BitMachine.BinaryGlobalRounding`, with `open LocalSearch Completion IntegralAssembly FiniteSampling Sampling.Comparison BinaryTaggedSets`):
--
--   ```lean
--   theorem rounded_program_s238r (e : ℕ) : ∃ v : ℚ, ∃ C : ℕ, ∃ Q : Polynomial ℕ, ∃ d : ℕ,
--       ∀ (I : RationalMetricInput) (_hD : I.clients.Nonempty) (M : ℚ) (_hM : 0<M),
--       let K := (BinaryGlobalCall.A.budget Q).eval (BinaryGlobalCall.integralPack I M []).length
--       ∃ out : (Fin K→Bool)→Finset (Fin I.pointCount),
--         (∀ seed, BinaryGlobalCall.run v C Q d (BinaryGlobalCall.pack I M (List.ofFn seed))=BinaryFinSet.encode (out seed)) ∧
--         (∀ seed,(out seed)⊆I.facilities ∧ (out seed).Nonempty ∧ (out seed).card≤I.budget) ∧
--         ∀ O⊆I.facilities, O.Nonempty→O.card≤I.budget→
--           (M:ℝ)≤(I.cost O:ℝ)→(I.cost O:ℝ)≤I.clients.card*(M:ℝ)→
--           (∀ seed,(I.cost (out seed):ℝ)≤6*(I.cost O:ℝ)) ∧
--           1-FailureBudget.failure gamma e I.size≤probability
--             (fun seed=>(I.cost (out seed):ℝ)≤(2-gamma/2)*(I.cost O:ℝ))
--   ```
--
--   **Definitions.** The statement is written with `OAI.MetricKMedianRecovery.FiniteSampling.probability` (definitions bundle `Q238L002` of this split); `OAI.MetricKMedianRecovery.FailureBudget.failure` (definitions bundle `Q238L004` of this split); `OAI.MetricKMedianRecovery.IntegralAssembly.gamma` (definitions bundle `Q238L009` of this split); `OAI.MetricKMedianRecovery.BitMachine.BinaryFinSet.encode` (definitions bundle `Q238L017` of this split); `OAI.MetricKMedianRecovery.BitMachine.BinaryGlobalCall.pack` (definitions bundle `Q238L026` of this split); `OAI.MetricKMedianRecovery.BitMachine.BinaryGlobalCall.integralPack` (definitions bundle `Q238L035` of this split); `OAI.MetricKMedianRecovery.BitMachine.BinaryGlobalCall.A.budget` (definitions bundle `Q238L052` of this split); `OAI.MetricKMedianRecovery.BitMachine.BinaryGlobalCall.run` (definitions bundle `Q238L054` of this split); `OAI.MetricKMedianRecovery.RationalMetricInput`, `OAI.MetricKMedianRecovery.RationalMetricInput.cost` and `OAI.MetricKMedianRecovery.RationalMetricInput.size` (the published bundle `Def_KMedianRecovery`).
--
--   **Used by.** The proof of `OAI.MetricKMedianRecovery.BitMachine.BinaryGlobalOuter.finite_program_s238r` of this split imports it.
-- source:
--   OpenAI, Single-Exponential Recovery and Bounded-Price Strictness for Metric k-Median, OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 125; paper: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Single-Exponential-Recovery-and-Bounded-Price-Strictness-for-Metric-k-Median-September-24-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Combinatorics/KMedianRecovery/Algorithms/GlobalRoundMetric.lean (declaration OAI.MetricKMedianRecovery.BitMachine.BinaryGlobalRounding.rounded_program)

import Mathlib
import Definitions.hex_ba.hex_85.Def_KMedianRecovery
import Definitions.hex_cc.hex_d9.Def_Q238L054

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MetricKMedianRecovery.BitMachine.BinaryGlobalRounding
open LocalSearch Completion IntegralAssembly FiniteSampling Sampling.Comparison BinaryTaggedSets
attribute [local irreducible] BinaryIntegralAll.output BinaryIntegralAll.run BinaryIntegralDispatch.budget
  BinaryGlobalCall.run

theorem rounded_program_s238r (e : ℕ) : ∃ v : ℚ, ∃ C : ℕ, ∃ Q : Polynomial ℕ, ∃ d : ℕ,
    ∀ (I : RationalMetricInput) (_hD : I.clients.Nonempty) (M : ℚ) (_hM : 0<M),
    let K := (BinaryGlobalCall.A.budget Q).eval (BinaryGlobalCall.integralPack I M []).length
    ∃ out : (Fin K→Bool)→Finset (Fin I.pointCount),
      (∀ seed, BinaryGlobalCall.run v C Q d (BinaryGlobalCall.pack I M (List.ofFn seed))=BinaryFinSet.encode (out seed)) ∧
      (∀ seed,(out seed)⊆I.facilities ∧ (out seed).Nonempty ∧ (out seed).card≤I.budget) ∧
      ∀ O⊆I.facilities, O.Nonempty→O.card≤I.budget→
        (M:ℝ)≤(I.cost O:ℝ)→(I.cost O:ℝ)≤I.clients.card*(M:ℝ)→
        (∀ seed,(I.cost (out seed):ℝ)≤6*(I.cost O:ℝ)) ∧
        1-FailureBudget.failure gamma e I.size≤probability
          (fun seed=>(I.cost (out seed):ℝ)≤(2-gamma/2)*(I.cost O:ℝ)) := by
  sorry
end MetricKMedianRecovery.BitMachine.BinaryGlobalRounding

end OAI
end

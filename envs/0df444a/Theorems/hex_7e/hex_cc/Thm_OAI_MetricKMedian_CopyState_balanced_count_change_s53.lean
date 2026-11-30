-- Prove2me | Theorems.hex_7e.hex_cc.Thm_OAI_MetricKMedian_CopyState_balanced_count_change_s53
-- name    : OAI.MetricKMedian.CopyState.balanced_count_change_s53
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-10-31T06:33:32.854997+00:00
-- url     : https://prove2.me/theorems/7ecc2f48-687a-4ee3-bc0c-74264dd91807
-- title:
--   OAI.MetricKMedian.CopyState.balanced_count_change_s53: intermediate lemma from OpenAI, The approximation threshold for metric k-median (result family 125)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.MetricKMedian.threshold`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *The approximation threshold for metric k-median (result family 125)*, OpenAI Math Release, September 24, 2026, result family 125, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.MetricKMedian.CopyState.balanced_count_change` of [lean/OAI/Combinatorics/KMedian/Process/PhysicalCountGeometry.lean](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Combinatorics/KMedian/Process/PhysicalCountGeometry.lean) at commit adc7f12, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.MetricKMedian.CopyState`, with `open Finset FixedBatch PhysicalPotential`):
--
--   ```lean
--    theorem balanced_count_change_s53 (A : Finset (Copy (F := F) Δ)) (G : A → Finset A)
--       (H : Finset A) (ω : HeavyAction (graphActions G) H → Bool) {g : ℝ}
--       (hg : 0 ≤ g) (hunit : g*(Δ:ℝ)=1) :
--       let D := heavyActions (graphActions G) H
--       let Z := PhysicalBatchLaw.balanced (balancedActions D Δ) (balancedConflicts D Δ) ω
--       mass g (next Δ A (roundErased A G H Z) (roundOpened A G H Z))-mass g A ≤ H.card
--   ```
--
--   **Definitions.** The statement is written with `OAI.MetricKMedian.CopyState.Copy` (definitions bundle `OAIQ053K002` of this split); `OAI.MetricKMedian.FixedBatch.Actions`, `OAI.MetricKMedian.FixedBatch.HeavyAction`, `OAI.MetricKMedian.FixedBatch.instDecidableEqHeavyAction` and `OAI.MetricKMedian.FixedBatch.instFintypeHeavyAction` (definitions bundle `OAIQ053K004` of this split); `OAI.MetricKMedian.PhysicalPotential.mass` (definitions bundle `OAIQ053K005` of this split); `OAI.MetricKMedian.CopyState.next` (definitions bundle `OAIQ053K017` of this split); `OAI.MetricKMedian.CopyState.roundErased`, `OAI.MetricKMedian.CopyState.roundOpened`, `OAI.MetricKMedian.FixedBatch.graphActions` and `OAI.MetricKMedian.FixedBatch.heavyActions` (definitions bundle `OAIQ053K018` of this split); `OAI.MetricKMedian.FixedBatch.balancedActions` and `OAI.MetricKMedian.FixedBatch.balancedConflicts` (definitions bundle `OAIQ053K020` of this split); `OAI.MetricKMedian.PhysicalBatchLaw.balanced` (definitions bundle `OAIQ053K026` of this split).
--
--   **Used by.** The proof of `OAI.MetricKMedian.SparseCopyState.physical_count_tail_s53` of this split imports it.
-- source:
--   OpenAI, The approximation threshold for metric k-median (result family 125), OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 125; paper: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/The-Approximation-Threshold-for-Metric-k-Median-September-24-2026/main.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Combinatorics/KMedian/Process/PhysicalCountGeometry.lean (declaration OAI.MetricKMedian.CopyState.balanced_count_change)

import Mathlib
import Definitions.hex_54.hex_b7.Def_OAIQ053K017
import Definitions.hex_7c.hex_54.Def_OAIQ053K018
import Definitions.hex_ce.hex_f3.Def_OAIQ053K020
import Definitions.hex_7a.hex_8b.Def_OAIQ053K026

section

attribute [-instance] _root_.OAI.MetricKMedian.PCP.LocalRelation.instDecidableEqVars _root_.OAI.MetricKMedian.PCP.Tableau.BoundedList.instFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
section

namespace MetricKMedian.CopyState
open Finset FixedBatch PhysicalPotential
variable {F : Type*} [DecidableEq F] {Δ : ℕ}

 theorem balanced_count_change_s53 (A : Finset (Copy (F := F) Δ)) (G : A → Finset A)
    (H : Finset A) (ω : HeavyAction (graphActions G) H → Bool) {g : ℝ}
    (hg : 0 ≤ g) (hunit : g*(Δ:ℝ)=1) :
    let D := heavyActions (graphActions G) H
    let Z := PhysicalBatchLaw.balanced (balancedActions D Δ) (balancedConflicts D Δ) ω
    mass g (next Δ A (roundErased A G H Z) (roundOpened A G H Z))-mass g A ≤ H.card := by
  sorry

end MetricKMedian.CopyState
end
end

end OAI
end

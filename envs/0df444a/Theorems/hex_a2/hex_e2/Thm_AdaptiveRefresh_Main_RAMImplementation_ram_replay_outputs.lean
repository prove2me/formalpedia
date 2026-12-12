-- Prove2me | Theorems.hex_a2.hex_e2.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_replay_outputs
-- name    : AdaptiveRefresh.Main.RAMImplementation.ram_replay_outputs
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-11T21:12:21.87536+00:00
-- url     : https://prove2.me/theorems/a2e2c07e-3976-5a1c-ada3-99b275c96947
-- title:
--   Pathwise RAM output matching on good tapes
-- statement:
--   Outside an exceptional set of RAM tapes of measure at most the half-failure budget, replay of a good reference run on unit tapes gives a terminating RAM run with matching outputs and valid size and work bounds.

import Definitions.hex_89.hex_cf.Def_AdaptiveRefresh_Main_RAMTapeReplay
open VehicleRoutingSurvey.Routing MeasureTheory AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation

theorem AdaptiveRefresh.Main.RAMImplementation.ram_replay_outputs (K n m T : ℕ) (η c : ℝ) (G : Graph) (S : Strategy)
    (hK : 1 ≤ K) (hη : 0 < η) (hu : η < 1/2) (hg : ValidGraph n G) (hm : G.length ≤ m)
    (hw : ∀ z ∈ G, z.weight = 1) (dense : n < G.length)
    (sampled : budgetSamplingRate K m η (initialMaxDegree n G) ≠ 1) :
    let q := 1-budgetSamplingRate K m η (initialMaxDegree n G)
    let F := replayTape K n m T η q G S
    let S' := replayAdversary K n m T η q G S
    0 < q ∧ q < 1 ∧ ∃ bad : Set (ℕ → ℝ),
      continuousTapeLaw bad ≤ ENNReal.ofReal (budgetFailureHalf m c) ∧
      ∀ ω, (∀ i, ω i ∈ Set.Ico (0:ℝ) 1) → (∀ i, F ω i ∈ Set.Ico (0:ℝ) 1) →
        F ω ∉ bad → ω ∈ budgetReferenceGood K n m T η G S' (fun _ _ => True) →
        SampledExecutionMatches K n m T η G S S' (sampledTransferBounds K c) (F ω) ω := by sorry

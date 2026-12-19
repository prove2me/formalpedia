-- Prove2me | Theorems.hex_91.hex_97.Thm_AdaptiveRefresh_Main_Reduction_scheduler_sampler_deletion_height_bounds
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_sampler_deletion_height_bounds
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-17T00:24:57.086487+00:00
-- url     : https://prove2.me/theorems/919792cd-45e3-53b8-8eea-4785a6b8b122
-- title:
--   A sampler deletion bounds the change in packed output height
-- statement:
--   Between adjacent sampler yields, height growth is bounded by the number of draws, and height loss is bounded by twice the number of steps.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_f7.hex_e7.Def_AdaptiveRefresh_Main_RAMProgram

set_option autoImplicit false

open VehicleRoutingSurvey.Routing AdaptiveRefresh.Main

namespace AdaptiveRefresh.Main.Reduction

theorem scheduler_sampler_deletion_height_bounds :
  (∀ (K n m T : ℕ) (η : ℝ) (G : Graph) (S : Strategy) (tape : ℕ → ℝ)
    (strength : 1 ≤ K) (valid : ValidGraph n G) (capacity : G.length ≤ m) (unit : ∀ e ∈ G, e.weight = 1)
    (positive : 0 < η) (draws : ∀ i, tape i ∈ Set.Ico (0 : ℝ) 1) (start ticks : ℕ),
    let P := RAMImplementation.sampledRefreshProgram K
    let step := onlineStep P n m 0 T η G true S tape
    let before := interaction P n m 0 T η G true S tape start
    let ch := step before
    let v := step^[ticks] ch
    before.done = false → before.machine.halted = false → P[before.machine.pc]? = some .yield →
    ch.done = false → v.done = false → v.machine.halted = false → P[v.machine.pc]? = some .yield → v.outputs = ch.outputs →
    v.machine.nm 0+before.history.2.2.length ≤ before.machine.nm 0+v.history.2.2.length) ∧
  (∀ (K n m T : ℕ) (η : ℝ) (G : Graph) (S : Strategy) (tape : ℕ → ℝ)
    (strength : 1 ≤ K) (valid : ValidGraph n G) (capacity : G.length ≤ m) (unit : ∀ e ∈ G, e.weight = 1)
    (positive : 0 < η) (draws : ∀ i, tape i ∈ Set.Ico (0 : ℝ) 1) (start ticks : ℕ),
    let P := RAMImplementation.sampledRefreshProgram K
    let run := onlineStep P n m 0 T η G true S tape
    let before := interaction P n m 0 T η G true S tape start
    let ch := run before
    let v := run^[ticks] ch
    (before.G.map Edge.id).Nodup →
    before.done = false → before.machine.halted = false → P[before.machine.pc]? = some .yield →
    ch.done = false → v.done = false → v.machine.halted = false → P[v.machine.pc]? = some .yield → v.outputs = ch.outputs →
    before.machine.nm 0 ≤ v.machine.nm 0+2*(ticks+1)) := by sorry

end AdaptiveRefresh.Main.Reduction

-- Prove2me | Theorems.hex_d1.hex_c5.Thm_AdaptiveRefresh_Main_RAMImplementation_OnlinePlacement_iterate_of_running
-- name    : AdaptiveRefresh.Main.RAMImplementation.OnlinePlacement.iterate_of_running
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-11T22:38:12.733357+00:00
-- url     : https://prove2.me/theorems/d1c5e02b-3c11-5fbd-801f-19b9d6404937
-- title:
--   Execution of a relocated online block
-- statement:
--   The embedded execution agrees with the standalone block while the block remains running, with its program counter offset by the prefix length.

import Definitions.hex_0f.hex_e9.Def_AdaptiveRefresh_Main_RAMRepairLayout
open MeasureTheory Filter Set VehicleRoutingSurvey.Routing
open scoped Classical BigOperators ENNReal Topology

theorem AdaptiveRefresh.Main.RAMImplementation.OnlinePlacement.iterate_of_running : ∀ (beforeCode sub suffix : AdaptiveRefresh.Main.OnlineProgram) (n m bk T k : ℕ) (η : ℝ) (G : AdaptiveRefresh.Main.Graph)
  (dec : Bool) (S : AdaptiveRefresh.Main.Strategy) (ω : ℕ → ℝ) (s : AdaptiveRefresh.Main.InteractionState),
  ((AdaptiveRefresh.Main.onlineStep sub n m bk T η G dec S ω)^[k] s).machine.halted = Bool.false →
    have full :=
      beforeCode ++
          List.map (AdaptiveRefresh.Main.RAMImplementation.OnlinePlacement.relocateOnline (List.length beforeCode))
            sub ++
        suffix;
    have v := (AdaptiveRefresh.Main.onlineStep sub n m bk T η G dec S ω)^[k] s;
    (AdaptiveRefresh.Main.onlineStep full n m bk T η G dec S ω)^[k]
        { machine := AdaptiveRefresh.Main.RAMImplementation.arithmeticAt (List.length beforeCode) s.machine, G := s.G,
          message := s.message, history := s.history, outputs := s.outputs, work := s.work, done := s.done } =
      { machine := AdaptiveRefresh.Main.RAMImplementation.arithmeticAt (List.length beforeCode) v.machine, G := v.G,
        message := v.message, history := v.history, outputs := v.outputs, work := v.work, done := v.done } := by sorry

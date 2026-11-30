-- Prove2me | Theorems.hex_6e.hex_05.Thm_MeasureTheory_stoppedProcess_min_eq_stoppedProcess
-- name    : MeasureTheory.stoppedProcess_min_eq_stoppedProcess
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:07:01.678513+00:00
-- url     : https://prove2.me/theorems/6e0588d9-b06e-46d0-acf6-2e08565f5809
-- title:
--   Measure Theory: stopped Process min eq stopped Process
-- statement:
--   The source theorem `MeasureTheory.stoppedProcess_min_eq_stoppedProcess` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/IsStoppingTime.lean#L9-L12

import Mathlib.Probability.Process.Stopping



open MeasureTheory

theorem MeasureTheory.stoppedProcess_min_eq_stoppedProcess {ι Ω E : Type*} [Nonempty ι] [LinearOrder ι]
    (X : ι → Ω → E) (τ : Ω → WithTop ι) {i j : ι} (hij : i ≤ j) :
    stoppedProcess X (fun ω ↦ min j (τ ω)) i = stoppedProcess X τ i := by sorry

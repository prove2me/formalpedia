-- Prove2me | Theorems.hex_8c.hex_b6.Thm_AdaptiveRefresh_Main_Reduction_scheduler_dense_timeline_specifications
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_dense_timeline_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-16T07:48:27.694116+00:00
-- url     : https://prove2.me/theorems/8cb63020-e4fe-5cfc-a838-fc7930111896
-- title:
--   Derive the full unweighted guarantee from the certified dense driver
-- statement:
--   The assembled frames satisfy their checkpoint bounds through termination. A uniform dense driver supplying these certified runs yields the Lemma 5.9 conclusion.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_a6.hex_85.Def_AdaptiveRefresh_Main_Reduction_SchedulerDenseTimeline

set_option autoImplicit false
open MeasureTheory
open scoped ENNReal

namespace AdaptiveRefresh.Main.Reduction

theorem scheduler_dense_timeline_specifications :
  (∀ {C φ ε A : ℝ} {n m : ℕ} {frame : Snapshot}
    (assembly : DenseFrameAssembly C φ ε A n m frame)
    (hC : 0 < C) (hφ : 0 < φ) (hε : 0 ≤ ε) (hA : 0 ≤ A),
    ReweightedSubgraph n frame.G frame.H ∧ SpectralApprox n ε frame.G frame.H ∧
      (frame.H.length : ℝ) ≤ A * (C * n * logCapacity m ^ 3)) ∧
  (∀ {State : Type*} (step : State → State) (observe : State → InteractionState)
    (entry : State) (B : ResourceBounds) (C φ ε A : ℝ) (n m T : ℕ)
    (finished : InteractionState → Prop) (invariant : Snapshot → State → Prop)
    (initial : ∃ ticks first, let s := step^[ticks] entry
      (observe s).outputs = [first] ∧ invariant first s ∧ Nonempty (DenseFrameAssembly C φ ε A n m first) ∧
      (first.work : ℝ) ≤ initBudget B n m ε ∧
      (0 : ℝ) ≤ updateBudget B m 0 ε)
    (advance : ∀ first s, invariant first s → ¬finished (observe s) →
      (∃ ticks, let t := step^[ticks] s
        finished (observe t) ∧ (observe t).outputs = (observe s).outputs) ∨
      ((observe s).outputs.length < T+1 ∧
        ∃ ticks frame,
          let t := step^[ticks] s
          (observe t).outputs = (observe s).outputs ++ [frame] ∧ invariant first t ∧
          Nonempty (DenseFrameAssembly C φ ε A n m frame) ∧
          (frame.work : ℝ) - first.work ≤ updateBudget B m (observe s).outputs.length ε)),
    ∃ k, let s := observe (step^[k] entry)
      finished s ∧ ∃ first rest, s.outputs = first::rest ∧ (first.work : ℝ) ≤ initBudget B n m ε ∧
      ∀ j frame, s.outputs[j]? = some frame → Nonempty (DenseFrameAssembly C φ ε A n m frame) ∧
        (frame.work : ℝ) - first.work ≤ updateBudget B m j ε) ∧
  (∀ (B : ResourceBounds) (n m : ℕ) (ε C φ A : ℝ)
    (s : InteractionState) (first : Snapshot) (rest : List Snapshot)
    (terminal : s.done = true ∨ s.machine.halted = true ∧ ¬UnweightedInput s.G)
    (outputs : s.outputs = first :: rest) (startup : (first.work : ℝ) ≤ initBudget B n m ε)
    (hC : 0 < C) (hφ : 0 < φ) (hε : 0 ≤ ε) (hA : 0 ≤ A)
    (hSize : A*(C*n*logCapacity m^3) ≤ sizeBudget B n m ε)
    (frames : ∀ i o, s.outputs[i]? = some o →
      Nonempty (DenseFrameAssembly C φ ε A n m o) ∧
        (o.work : ℝ)-first.work ≤ updateBudget B m i ε),
    s ∈ schedulerTerminalEvent B n m ε) ∧
  (∀ {slots : ℕ} {P : OnlineProgram} {B : ResourceBounds}
    {C φ ε A : ℝ} {n m T : ℕ} {G : Graph} {S : Strategy} {tapes : Fin (slots+1) → BucketTape}
    (path : BernsteinFramePath slots P B C φ ε A n m T G S tapes)
    (hC : 0 < C) (hφ : 0 < φ) (hε : 0 ≤ ε) (hA : 0 ≤ A)
    (size : A*(C*n*logCapacity m^3) ≤ sizeBudget B n m ε),
    ∃ ticks, ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (({G := G} : InteractionState),tapes)).1 ∈
      schedulerTerminalEvent B n m ε) ∧
  (∀ (scheduled : ℕ → ℕ → ℕ → ℕ → OnlineProgram → OnlineProgram)
    (compile : ∀ C K samplingK d P, ∃ dense, unweightedSchedulerProgram dense = scheduled C K samplingK d P)
    (driver : BernsteinScheduledDriver scheduled),
    bernsteinLemma59) := by sorry

end AdaptiveRefresh.Main.Reduction

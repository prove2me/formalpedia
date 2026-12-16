-- Prove2me | Theorems.hex_96.hex_01.Thm_AdaptiveRefresh_Main_Reduction_scheduler_yield_guard_specifications
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_yield_guard_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-15T22:56:04.135858+00:00
-- url     : https://prove2.me/theorems/96010bfd-b13f-5697-a5f1-3e2fd1848660
-- title:
--   Yield, resume and guarded execution for the expander scheduler
-- statement:
--   Resuming a yield agrees with the ordinary machine step. Guarded execution agrees with the installed code until it leaves the block, with the recorded draw history preserved.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_ac.hex_1e.Def_AdaptiveRefresh_Main_Reduction_SchedulerYieldGuards

set_option autoImplicit false
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem scheduler_yield_guard_specifications :
  (∀ (n m b : ℕ) (dec : Bool) (G : Graph),
    deliver n m b dec G ([], []) = none) ∧
  (∀ {P : OnlineProgram} {n m b T : ℕ} {ε : ℝ}
    {G : Graph} {dec : Bool} {S : Strategy} {ω : ℕ → ℝ} {s : InteractionState}
    (hd : s.done = false) (hh : s.machine.halted = false)
    (hYield : P[s.machine.pc]? = some .yield),
    let paused := pausedYield P n m b T ε G dec ω s
    resumeYield n m b T dec paused (S paused.history) =
      onlineStep P n m b T ε G dec S ω s) ∧
  (∀ {P : OnlineProgram} {n m b T : ℕ} {ε : ℝ}
    {G : Graph} {dec : Bool} {ω : ℕ → ℝ} {s : InteractionState}
    (hd : s.done = false) (hh : s.machine.halted = false)
    (hYield : P[s.machine.pc]? = some .yield),
    let paused := pausedYield P n m b T ε G dec ω s
    paused.outputs = s.outputs ++ [⟨s.G, readOutput s.machine, s.work + 1⟩] ∧
      paused.G = s.G ∧ paused.work = s.work + 1 ∧ paused.done = true ∧
      paused.history.2.2 = s.history.2.2) ∧
  (∀ (n m b T : ℕ) (dec : Bool)
    (paused : InteractionState) (msg : EncodedUpdate),
    let resumed := resumeYield n m b T dec paused msg
    resumed.work = paused.work ∧ resumed.outputs = paused.outputs ∧
      resumed.history.2.2 = paused.history.2.2 ∧ resumed.machine = paused.machine) ∧
  (∀ {n m b T : ℕ} {dec : Bool}
    {paused : InteractionState} {msg : EncodedUpdate} {next : Graph}
    (hHorizon : paused.outputs.length ≤ T) (hDeliver : deliver n m b dec paused.G msg = some next),
    let resumed := resumeYield n m b T dec paused msg
    resumed.G = next ∧ resumed.done = false ∧ resumed.message = msg ∧
      resumed.outputs = paused.outputs ∧ resumed.machine = paused.machine) ∧
  (∀ {P : OnlineProgram} {n m b T : ℕ} {ε : ℝ} {G : Graph}
    {dec : Bool} {S : Strategy} {ω : ℕ → ℝ} (s : InteractionState) (ticks : ℕ)
    (same : ((onlineStep P n m b T ε G dec S ω)^[ticks] s).outputs = s.outputs),
    ((onlineStep P n m b T ε G dec S ω)^[ticks] s).G = s.G) ∧
  (∀ {P : OnlineProgram} {n m b T : ℕ} {ε : ℝ}
    {G : Graph} {dec : Bool} {S : Strategy} {ω : ℕ → ℝ} (s : InteractionState)
    (running : s.done = false) (ticks : ℕ)
    (done : ((onlineStep P n m b T ε G dec S ω)^[ticks] s).done = true),
    ∃ k, s.outputs.length < ((onlineStep P n m b T ε G dec S ω)^[k] s).outputs.length) ∧
  (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool)
    (S : Strategy) (ω : ℕ → ℝ) (ticks : ℕ)
    (hasOutput : 0 < (interaction P n m b T ε G dec S ω ticks).outputs.length),
    ∃ i < ticks,
      let v := interaction P n m b T ε G dec S ω i
      v.done = false ∧ v.machine.halted = false ∧ P[v.machine.pc]? = some .yield ∧
      (interaction P n m b T ε G dec S ω (i+1)).outputs = (interaction P n m b T ε G dec S ω ticks).outputs) ∧
  (∀ {P : OnlineProgram} {n m b T : ℕ} {ε : ℝ}
    {G : Graph} {dec : Bool} {S : Strategy} {ω : ℕ → ℝ} {s : InteractionState}
    (hEventually : ∃ t : ℕ, s.outputs.length <
      ((onlineStep P n m b T ε G dec S ω)^[t] s).outputs.length),
    ∃ k : ℕ,
      let before := (onlineStep P n m b T ε G dec S ω)^[k] s
      let paused := (pausedYield P n m b T ε G dec ω)^[k + 1] s
      before.outputs = s.outputs ∧ before.done = false ∧ before.machine.halted = false ∧
      P[before.machine.pc]? = some .yield ∧
      paused = pausedYield P n m b T ε G dec ω before ∧
      ∀ i < k, let c := (onlineStep P n m b T ε G dec S ω)^[i] s
        c.done = false ∧ c.machine.halted = false ∧ ∃ op, P[c.machine.pc]? = some op ∧ op ≠ .yield) ∧
  (∀ (pre code post : OnlineProgram) (n m T : ℕ) (ε : ℝ) (G : Graph)
    (S : Strategy) (ω : (ℕ → ℝ)) (s : InteractionState) (ticks : ℕ),
    let guarded := onlineStep (bernsteinGuardedBlock pre.length code) n m 0 T ε G false S ω
    let installed := onlineStep (pre++code++post) n m 0 T ε G false S ω
    let endpoint := guarded^[ticks] s
    endpoint.done = false → endpoint.machine.halted = false →
      (∀ i ≤ ticks, installed^[i] s = guarded^[i] s) ∧
      ∀ i < ticks, let q := installed^[i] s
        pre.length ≤ q.machine.pc ∧ q.machine.pc < pre.length+code.length) ∧
  (∀ (P : OnlineProgram) (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (ω : (ℕ → ℝ))
    (s : InteractionState) {i ticks : ℕ} (bound : i ≤ ticks),
    ((onlineStep P n m 0 T ε G false S ω)^[i] s).history.2.2 <+:
      ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).history.2.2) ∧
  (∀ (P : OnlineProgram) (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (ω : (ℕ → ℝ))
    (s : InteractionState) {ticks : ℕ}
    (closed : ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).history.2.2 = s.history.2.2),
    ∀ i ≤ ticks, ((onlineStep P n m 0 T ε G false S ω)^[i] s).history.2.2 = s.history.2.2) ∧
  (∀ {cut : ℕ} {P : OnlineProgram} (fits : cut ≤ P.length),
    (bernsteinProtectBefore cut P).length = P.length) ∧
  (∀ {cut : ℕ} {pre : OnlineProgram}
    (fits : cut ≤ pre.length) (post : OnlineProgram),
    bernsteinProtectBefore cut (pre++post) = bernsteinProtectBefore cut pre++post) ∧
  (∀ (P : OnlineProgram) {cut : ℕ} (fits : cut ≤ P.length)
    (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (ω : ℕ → ℝ)
    (s : InteractionState) (ticks : ℕ),
    let guarded := onlineStep (bernsteinProtectBefore cut P) n m 0 T ε G false S ω
    let installed := onlineStep P n m 0 T ε G false S ω
    (guarded^[ticks] s).done = false → (guarded^[ticks] s).machine.halted = false →
    installed^[ticks] s = guarded^[ticks] s ∧
      ∀ i < ticks, cut ≤ (installed^[i] s).machine.pc) := by sorry

end AdaptiveRefresh.Main.Reduction

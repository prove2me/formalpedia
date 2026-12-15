-- Prove2me | Theorems.hex_49.hex_3e.Thm_AdaptiveRefresh_Main_Reduction_tape_replay_specifications
-- name    : AdaptiveRefresh.Main.Reduction.tape_replay_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-15T22:16:58.392886+00:00
-- url     : https://prove2.me/theorems/493e3dcb-ff7c-55f5-8d12-77a8d53455f9
-- title:
--   Replay tapes, recorded draws, and output prefixes in online executions
-- statement:
--   Recorded draws agree with the corresponding tape entries. Online execution preserves the recorded output prefix and appends snapshots at yields. The replay and yield counters identify the relevant positions in the history.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_8a.hex_03.Def_AdaptiveRefresh_Main_Reduction_TapeReplay

set_option autoImplicit false
open MeasureTheory Filter
open scoped Topology

open private frameFields replayHit replayHit_exists from Definitions.hex_8a.hex_03.Def_AdaptiveRefresh_Main_Reduction_TapeReplay

namespace AdaptiveRefresh.Main.Reduction

theorem tape_replay_specifications :
  (Measurable replayTape) ∧
  (∀ (hist : History) (i : ℕ) (hi : i < hist.2.2.length),
    replayTape hist i = hist.2.2[i]) ∧
  (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω ν : ℕ → ℝ) (s : InteractionState),
    let f := onlineStep P n m b T ε G dec S
    s.history.2.2.length ≤ (f ω s).history.2.2.length ∧
      ((∀ i < (f ω s).history.2.2.length, ω i = ν i) → f ω s = f ν s)) ∧
  (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState),
    let l := s.history.2.2
    let l' := (onlineStep P n m b T ε G dec S ω s).history.2.2
    l' = l ∨ l' = l ++ [ω l.length]) ∧
  (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (k : ℕ),
    let l := (interaction P n m b T ε G dec S ω k).history.2.2
    ∀ i < l.length, l[i]? = some (ω i)) ∧
  (∀ (isMatch : History → ℕ → Prop) (h : History)
    (hit : ∃ j, isMatch h j),
    isMatch h (replayIndex isMatch h)) ∧
  (Measurable childYieldCount) ∧
  (∀ {k l : ℕ} {xs ys : List ℕ}
    (hx : RecordedUpdatePrefix k xs) (hy : RecordedUpdatePrefix l ys),
    RecordedUpdatePrefix (k+l) (xs++ys)) ∧
  (∀ {s : InteractionState}
    (h : RecordedUpdatePrefix s.outputs.length s.history.1),
    childYieldCount (preYieldHistory s) = s.outputs.length+1) ∧
  (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hd : s.done = false) (hh : s.machine.halted = false)
    (hfetch : P[s.machine.pc]? = some .yield)
    (horizon : s.outputs.length+1 < T+1) (G' : Graph)
    (hdelivered : deliver n m b dec s.G (S (preYieldHistory s)) = some G'),
    let h := preYieldHistory s
    let msg := S h
    onlineStep P n m b T ε G dec S ω s =
      {s with
        machine := {s.machine with pc := s.machine.pc+1}
        work := s.work+1
        outputs := s.outputs ++ [⟨s.G,readOutput s.machine,s.work+1⟩]
        G := G'
        message := msg
        history := (h.1 ++ msg.1,h.2.1 ++ msg.2,h.2.2)}) ∧
  (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hd : s.done = false) (hh : s.machine.halted = false)
    (hfetch : P[s.machine.pc]? = some .yield),
    (onlineStep P n m b T ε G dec S ω s).outputs =
      s.outputs ++ [⟨s.G,readOutput s.machine,s.work+1⟩]) ∧
  (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hd : s.done = false) (hh : s.machine.halted = false)
    {op : OnlineInstruction} (hfetch : P[s.machine.pc]? = some op) (hny : op ≠ .yield),
    let u := onlineStep P n m b T ε G dec S ω s
    u.G = s.G ∧ u.work = s.work+1 ∧ u.outputs = s.outputs ∧
      u.message = s.message ∧ u.history.1 = s.history.1) ∧
  (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState),
    s.outputs <+: (onlineStep P n m b T ε G dec S ω s).outputs) ∧
  (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) {i j : ℕ} (hij : i ≤ j),
    (interaction P n m b T ε G dec S ω i).outputs <+:
      (interaction P n m b T ε G dec S ω j).outputs) ∧
  (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) {i j : ℕ} (hij : i ≤ j)
    (hinactive : (interaction P n m b T ε G dec S ω i).done = true ∨
      (interaction P n m b T ε G dec S ω i).machine.halted = true),
    interaction P n m b T ε G dec S ω j = interaction P n m b T ε G dec S ω i) := by sorry

end AdaptiveRefresh.Main.Reduction

-- Prove2me | Theorems.hex_74.hex_25.Thm_AdaptiveRefresh_Main_Reduction_scheduler_store_log_specifications
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_store_log_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-15T23:05:01.821489+00:00
-- url     : https://prove2.me/theorems/742508cc-241b-55a1-aa14-207fe06319bd
-- title:
--   Correctness of logging child writes and replaying affected output rows
-- statement:
--   The logging instructions append the correct write entry and preserve the existing log. Replaying the affected rows preserves the untouched output rows and recovers the projected child output.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_a6.hex_16.Def_AdaptiveRefresh_Main_Reduction_SchedulerStoreLog

set_option autoImplicit false
open VehicleRoutingSurvey.Routing

open private shiftPC from Definitions.hex_ef.hex_9f.Def_AdaptiveRefresh_Main_Reduction_InstructionBlocks
open private logPointerSetup encodeLoggedStore from Definitions.hex_a6.hex_16.Def_AdaptiveRefresh_Main_Reduction_SchedulerStoreLog

namespace AdaptiveRefresh.Main.Reduction

theorem scheduler_store_log_specifications :
  (∀ (b offset i : ℕ),
    ledgerLogAddress b offset (i+1) = ledgerLogAddress b offset i + 8*2^b) ∧
  (∀ (b offset : ℕ),
    Function.Injective (ledgerLogAddress b offset)) ∧
  (∀ (s : ArithmeticState) (hp : s.pc = 0) (hl : s.halted = false),
    let t := (arithmeticStep storeLogArenaCode)^[2*(4*s.nr 2+6)+10] s
    t.pc = 28 ∧ t.halted = false ∧ t.nr 1 = s.nr 1 ∧ t.nr 2 = s.nr 2 ∧ t.nr 56 = s.nr 56 ∧
      t.nr 38 = ledgerLogAddress (s.nr 2) (s.nr 56) 0 ∧ t.nr 40 = t.nr 38 ∧
      t.nr 41 = 8*2^s.nr 2 ∧ t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ j, 42 ≤ j → t.nr j = s.nr j)) ∧
  (∀ {s t : ArithmeticState}
    (ready : ChildLogConfigured s) (h : ChildRunFrame s t),
    ChildLogConfigured t) ∧
  (∀ (b offset : ℕ),
    StrictMono (ledgerLogAddress b offset)) ∧
  (∀ (b offset first count : ℕ),
    ledgerLogAddress b offset (first+count) = ledgerLogAddress b offset first+count*(8*2^b)) ∧
  (∀ {s t u : ArithmeticState} {log : List (Bool × ℕ)}
    (segment : ChildLogSegment s t log) (cursor : u.nr 40 = t.nr 40)
    (copies : ∀ i, ledgerLogAddress (s.nr 2) (s.nr 56) i < t.nr 40 →
      u.nm (ledgerLogAddress (s.nr 2) (s.nr 56) i) = t.nm (ledgerLogAddress (s.nr 2) (s.nr 56) i)),
    ChildLogSegment s u log) ∧
  (∀ {s t : ArithmeticState} (ready : ChildLogConfigured s)
    (cursor : t.nr 40 = s.nr 40),
    ChildLogSegment s t []) ∧
  (∀ {s t : ArithmeticState} (ready : ChildLogConfigured s)
    (bank : Bool) (address : ℕ) (cursor : t.nr 40 = s.nr 40+s.nr 41)
    (written : t.nm (s.nr 40) = 2*address+(if bank then 1 else 0)),
    ChildLogSegment s t [(bank,address)]) ∧
  (∀ {s t u : ArithmeticState} {old new : List (Bool × ℕ)}
    (left : ChildLogSegment s t old) (right : ChildLogSegment t u new)
    (frame : ChildRunFrame s t) (later : ChildRunFrame t u) (ready : ChildLogConfigured s),
    ChildLogSegment s u (old ++ new)) ∧
  (∀ (s : ArithmeticState) (bank : Bool) (address i : ℕ)
    (hp : s.pc = 0) (hl : s.halted = false)
    (cursor : s.nr 40 = ledgerLogAddress (s.nr 2) (s.nr 56) i)
    (stride : s.nr 41 = 8*2^s.nr 2),
    let t := (arithmeticStep (appendStoreLogCode bank address))^[5] s
    t.pc = 5 ∧ t.halted = false ∧ t.nr 40 = ledgerLogAddress (s.nr 2) (s.nr 56) (i+1) ∧
      t.nm = Function.update s.nm (s.nr 40) (2*s.nr (childReg address)+(if bank then 1 else 0)) ∧
      t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ j, j ≠ 40 → j ≠ 42 → j ≠ 43 → t.nr j = s.nr j)) ∧
  (∀ {b offset i ctx cell : ℕ}
    (positive : 0 < ctx) (fits : ctx < 2^b),
    ledgerLogAddress b offset i ≠ contextAddress b ctx (offset+cell)) ∧
  (∀ (s : ArithmeticState) (bank : Bool) (address i pc : ℕ)
    (hp : s.pc = 0) (hl : s.halted = false)
    (positive : 0 < s.nr 1) (fits : s.nr 1 < 2^s.nr 2)
    (cursor : s.nr 40 = ledgerLogAddress (s.nr 2) (s.nr 56) i)
    (stride : s.nr 41 = 8*2^s.nr 2),
    let t := (arithmeticStep (appendStoreLogCode bank address))^[5] s
    activeChildState t pc = activeChildState s pc) ∧
  (∀ (s : ArithmeticState) (bank : Bool) (address i : ℕ)
    (hp : s.pc = 0) (hl : s.halted = false)
    (cursor : s.nr 40 = ledgerLogAddress (s.nr 2) (s.nr 56) i)
    (stride : s.nr 41 = 8*2^s.nr 2),
    ChildRunFrame s ((arithmeticStep (appendStoreLogCode bank address))^[5] s)) ∧
  (∀ (pre post : OnlineProgram) (bank : Bool) (address i pc n m b T : ℕ)
    (ε : ℝ) (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hp : s.machine.pc = pre.length) (hl : s.machine.halted = false) (hd : s.done = false)
    (positive : 0 < s.machine.nr 1) (fits : s.machine.nr 1 < 2^s.machine.nr 2)
    (cursor : s.machine.nr 40 = ledgerLogAddress (s.machine.nr 2) (s.machine.nr 56) i)
    (stride : s.machine.nr 41 = 8*2^s.machine.nr 2),
    let P := embedCoreBlock pre (appendStoreLogCode bank address) post
    let t := (onlineStep P n m b T ε G dec S ω)^[5] s
    t = {s with machine := t.machine,work := s.work+5} ∧
      t.machine.pc = pre.length+5 ∧
      t.machine.nr 40 = ledgerLogAddress (s.machine.nr 2) (s.machine.nr 56) (i+1) ∧
      t.machine.nm = Function.update s.machine.nm (s.machine.nr 40)
        (2*s.machine.nr (childReg address)+(if bank then 1 else 0)) ∧
      activeChildState t.machine pc = activeChildState s.machine pc ∧ ChildRunFrame s.machine t.machine ∧
      (∀ j < 5, let q := (onlineStep P n m b T ε G dec S ω)^[j] s
        pre.length ≤ q.machine.pc ∧ q.machine.pc < pre.length+5)) ∧
  (∀ {s t u : ArithmeticState} {first second : List (Bool × ℕ)}
    (left : ChildStoreTrace s first t) (right : ChildStoreTrace t second u),
    ChildStoreTrace s (first ++ second) u) ∧
  (∀ {s t u : ArithmeticState} {log : List (Bool × ℕ)}
    (trace : ChildStoreTrace s log t) (nat : u.nm = t.nm) (real : u.rm = t.rm),
    ChildStoreTrace s log u) ∧
  (∀ (code : List ArithmeticInstruction)
    (s : ArithmeticState) (op : ArithmeticInstruction)
    (live : s.halted = false) (fetch : code[s.pc]? = some op),
    ChildStoreTrace s (childStoreAt op s) (arithmeticStep code s)) ∧
  (∀ {s t : ArithmeticState} {log : List (Bool × ℕ)}
    (h : ChildStoreTrace s log t) (a : ℕ),
    ((false,a) ∉ log → t.nm a = s.nm a) ∧
    ((true,a) ∉ log → t.rm a = s.rm a)) ∧
  (∀ {s t : ArithmeticState} {log : List (Bool × ℕ)}
    (h : ChildStoreTrace s log t) (i : ℕ) (existsAtBoth : i < s.nm 0 ↔ i < t.nm 0)
    (id : (false,3*i+1) ∉ log) (u : (false,3*i+2) ∉ log)
    (v : (false,3*i+3) ∉ log) (weight : (true,i) ∉ log),
    (readOutput s)[i]? = (readOutput t)[i]?) ∧
  (∀ {s t : ArithmeticState} {log : List (Bool × ℕ)}
    (h : ChildStoreTrace s log t) (i : ℕ) (quiet : i ∉ changedChildRows (s.nm 0) (t.nm 0) log),
    (readOutput s)[i]? = (readOutput t)[i]?) ∧
  (∀ {s t : ArithmeticState} {log : List (Bool × ℕ)}
    (trace : ChildStoreTrace s log t) (project : Edge → Option Edge),
    let rows := changedChildRows (s.nm 0) (t.nm 0) log
    let old i := (readOutput s)[i]?.bind project
    let next i := (readOutput t)[i]?.bind project
    rows.foldl (fun state row => Function.update state row (next row)) old = next) := by sorry

end AdaptiveRefresh.Main.Reduction

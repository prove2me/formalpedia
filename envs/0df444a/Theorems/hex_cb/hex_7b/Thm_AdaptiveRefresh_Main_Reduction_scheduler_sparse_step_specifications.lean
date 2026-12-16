-- Prove2me | Theorems.hex_cb.hex_7b.Thm_AdaptiveRefresh_Main_Reduction_scheduler_sparse_step_specifications
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_sparse_step_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-16T00:45:12.759163+00:00
-- url     : https://prove2.me/theorems/cb7b9ea8-bb38-561e-aab9-732a93a212b6
-- title:
--   Correctness of the exact scheduler's packed operations
-- statement:
--   The dispatcher reaches the sparse branch when required. Initialization, edge reads, packed updates and yields realize the corresponding graph operations and preserve the index.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_52.hex_58.Def_AdaptiveRefresh_Main_Reduction_SchedulerSparseSteps

set_option autoImplicit false
open VehicleRoutingSurvey.Routing AdaptiveRefresh.Main.RAMImplementation

namespace AdaptiveRefresh.Main.Reduction

theorem scheduler_sparse_step_specifications :
  (∀ (G : Graph) (h : ValidGraph 0 G),
    G = []) ∧
  (∀ (m r : ℕ) (msg : EncodedUpdate),
    deliver 0 m r false [] msg = none) ∧
  (∀ {n m r : ℕ} {G G' : Graph} {msg : EncodedUpdate}
    (hg : ValidGraph n G) (hm : G.length ≤ m) (h : deliver n m r false G msg = some G'),
    ValidGraph n G' ∧ G'.length ≤ m) ∧
  (∀ {n m r : ℕ} {G G' : Graph} {msg : EncodedUpdate}
    (h : deliver n m r false G msg = some G'),
    (∃ e : Edge, msg = ([0,e.id,e.u,e.v],[e.weight]) ∧ G' = G ++ [e]) ∨
      (∃ id, msg = ([1,id],[]) ∧ (∃ e ∈ G, e.id = id) ∧
        G' = G.filter (fun e => e.id ≠ id))) ∧
  (∀ (r n m T : ℕ) (child : OnlineProgram) (ε : ℝ) (G : Graph)
    (S : Strategy) (ω : ℕ → ℝ),
    let ticks := if n = 0 then 5 else 6
    let q := interaction (unweightedSchedulerProgram child) n m r T ε G false S ω ticks
    q.machine.pc = (if n = 0 ∨ m ≤ n then 6 else 95) ∧ q.work = ticks ∧
      q.done = false ∧ q.machine.halted = false ∧ q.G = G ∧ q.outputs = [] ∧
      q.machine.nm = (fun _ => 0) ∧ q.machine.rm = (fun _ => 0) ∧
      q.machine.nr 32 = n ∧ q.machine.nr 25 = m) ∧
  (∀ (r n m T : ℕ) (child : OnlineProgram) (ε : ℝ) (G : Graph)
    (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (hp : s.machine.pc = 6)
    (hh : s.machine.halted = false) (hd : s.done = false),
    let P := unweightedSchedulerProgram child
    let u := (onlineStep P n m r T ε G false S ω)^[11] s
    u.machine.pc = 17 ∧ u.work = s.work+11 ∧ u.machine.halted = false ∧ u.done = false ∧
    u.machine.nr 0 = 0 ∧ u.machine.nr 1 = 1 ∧ u.machine.nr 2 = 3*m+1 ∧
    u.machine.nr 41 = G.length ∧ u.machine.nr 48 = 3 ∧ u.machine.nr 49 = 1 ∧ u.machine.nr 50 = 0 ∧
    u.machine.nm = s.machine.nm ∧ u.machine.rm = s.machine.rm ∧ u.outputs = s.outputs ∧
    u.G = s.G ∧ u.history = s.history) ∧
  (∀ (r m T : ℕ) (child : OnlineProgram) (ε : ℝ) (S : Strategy)
    (ω : ℕ → ℝ),
    let u := interaction (unweightedSchedulerProgram child) 0 m r T ε [] false S ω 18
    u.done = true ∧ u.outputs = [⟨[],[],18⟩]) ∧
  (∀ (P : OnlineProgram) (n m r T : ℕ) (ε : ℝ)
    (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hd : s.done = false) (hh : s.machine.halted = false)
    (hy : P[s.machine.pc]? = some .yield),
    let u := onlineStep P n m r T ε G false S ω s
    u.outputs = s.outputs ++ [⟨s.G, readOutput s.machine, s.work+1⟩] ∧
    u.work = s.work+1 ∧ u.machine = {s.machine with pc := s.machine.pc+1} ∧
    (u.done = true ∨ ∃ msg, deliver n m r false s.G msg = some u.G ∧ u.message = msg)) ∧
  (∀ (r n m T : ℕ) (child : OnlineProgram) (ε : ℝ)
    (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hp : s.machine.pc = 43) (hd : s.done = false) (hh : s.machine.halted = false)
    (h0 : s.machine.nr 0 = 0) (h1 : s.machine.nr 1 = 1)
    (tag id : ℕ) (hmsg : s.message.1.take 2 = [tag,id]),
    let P := unweightedSchedulerProgram child
    let u := (onlineStep P n m r T ε G false S ω)^[3] s
    u = {s with
      work := s.work+3
      machine := {s.machine with
        pc := if tag = 0 then 46 else 66
        nr := Function.update (Function.update s.machine.nr 10 tag) 3 id}}) ∧
  (∀ (r n m T : ℕ) (child : OnlineProgram) (ε : ℝ)
    (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (i : Fin G.length)
    (hp : s.machine.pc = 17) (hd : s.done = false) (hh : s.machine.halted = false)
    (hone : s.machine.nr 1 = 1) (hN : s.machine.nr 41 = G.length)
    (hNat : s.machine.nr 48 = 3*i.val+3) (hReal : s.machine.nr 49 = i.val+1)
    (hIndex : s.machine.nr 50 = i.val),
    let P := unweightedSchedulerProgram child
    let u := (onlineStep P n m r T ε G false S ω)^[9] s
    u.machine.pc = 26 ∧ u.work = s.work+9 ∧ u.G = s.G ∧ u.outputs = s.outputs ∧
      u.done = false ∧ u.machine.halted = false ∧
      u.machine.nr 3 = G[i].id ∧ u.machine.nr 8 = G[i].u ∧ u.machine.nr 9 = G[i].v ∧
      u.machine.rr 0 = G[i].weight ∧ u.machine.nr 48 = 3*(i.val+1)+3 ∧
      u.machine.nr 49 = i.val+2 ∧ u.machine.nr 50 = i.val ∧
      u.machine.nm = s.machine.nm ∧ u.machine.rm = s.machine.rm ∧
      u.machine.nr 0 = s.machine.nr 0 ∧ u.machine.nr 1 = 1 ∧
      u.machine.nr 2 = s.machine.nr 2 ∧ u.machine.nr 41 = G.length) ∧
  (∀ (r n m T : ℕ) (child : OnlineProgram) (ε : ℝ)
    (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (entry : ℕ)
    (he : entry = 26 ∨ entry = 51) (hp : s.machine.pc = entry)
    (hd : s.done = false) (hh : s.machine.halted = false)
    (h0 : s.machine.nr 0 = 0) (h1 : s.machine.nr 1 = 1) (hb : s.machine.nr 2 = 3*m+1)
    (e : Edge) (hid : s.machine.nr 3 = e.id) (hu : s.machine.nr 8 = e.u)
    (hv : s.machine.nr 9 = e.v) (hw : s.machine.rr 0 = e.weight)
    (hcap : s.machine.nm 0 + 1 ≤ m),
    let u := (onlineStep (unweightedSchedulerProgram child) n m r T ε G false S ω)^[14] s
    u.machine.pc = entry+14 ∧ u.done = false ∧ u.machine.halted = false ∧
      u.work = s.work+14 ∧ u.G = s.G ∧ u.outputs = s.outputs ∧
      readOutput u.machine = readOutput s.machine ++ [e] ∧
      (∀ id, u.machine.nm ((3*m+1)+id) =
        if id = e.id then s.machine.nm 0+1 else s.machine.nm ((3*m+1)+id)) ∧
      (∀ i, i ≤ 3 ∨ 11 < i → u.machine.nr i = s.machine.nr i)) ∧
  (∀ (r n m T : ℕ) (child : OnlineProgram) (ε : ℝ)
    (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hp : s.machine.pc = 40) (hd : s.done = false) (hh : s.machine.halted = false)
    (h1 : s.machine.nr 1 = 1),
    let u := (onlineStep (unweightedSchedulerProgram child) n m r T ε G false S ω)^[2] s
    u = {s with
      work := s.work+2
      machine := {s.machine with
        pc := 17
        nr := Function.update s.machine.nr 50 (s.machine.nr 50+1)}}) ∧
  (∀ {base : ℕ} {s : ArithmeticState} {G : Graph} {id : ℕ}
    (hIndex : WeightedPackedIndex base s) (hOutput : (readOutput s).Perm G)
    (hLive : ∃ e ∈ G, e.id = id),
    ∃ i < s.nm 0, s.nm (base+id) = i+1 ∧ ((readOutput s)[i]?).map Edge.id = some id) ∧
  (∀ {base : ℕ} {s u : ArithmeticState} {e : Edge}
    (hIndex : WeightedPackedIndex base s) (hFresh : e.id ∉ (readOutput s).map Edge.id)
    (hOutput : readOutput u = readOutput s ++ [e])
    (hDict : ∀ id, u.nm (base+id) = if id = e.id then s.nm 0+1 else s.nm (base+id)),
    WeightedPackedIndex base u) ∧
  (∀ {base id slot : ℕ} {s u : ArithmeticState}
    (hIndex : WeightedPackedIndex base s) (hbase : 3*s.nm 0 < base)
    (hpos : s.nm (base+id) = slot+1) (hslot : slot < s.nm 0)
    (hnm : u.nm = Function.update (exactDeleteMemory s.nm base id) (base+id) 0)
    (hout : (readOutput u).Perm ((readOutput s).filter fun e => e.id ≠ id)),
    WeightedPackedIndex base u) ∧
  (∀ (r n m T : ℕ) (child : OnlineProgram) (ε : ℝ)
    (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hp : s.machine.pc = 66) (hd : s.done = false) (hh : s.machine.halted = false)
    (h0 : s.machine.nr 0 = 0) (h1 : s.machine.nr 1 = 1) (hb : s.machine.nr 2 = 3*m+1)
    (id : ℕ) (hid : s.machine.nr 3 = id) (hlen : s.machine.nm 0 ≤ m)
    (slot : ℕ) (hslot : slot < s.machine.nm 0)
    (hpos : s.machine.nm (3*m+1+id) = slot+1)
    (hID : ((readOutput s.machine)[slot]?).map Edge.id = some id)
    (hnd : ((readOutput s.machine).map Edge.id).Nodup),
    let u := (onlineStep (unweightedSchedulerProgram child) n m r T ε G false S ω)^[28] s
    u.machine.pc = 94 ∧ u.done = false ∧ u.machine.halted = false ∧
      u.work = s.work+28 ∧ u.G = s.G ∧ u.outputs = s.outputs ∧
      (readOutput u.machine).Perm ((readOutput s.machine).filter fun e => e.id ≠ id) ∧
      u.machine.nm = Function.update (exactDeleteMemory s.machine.nm (3*m+1) id) (3*m+1+id) 0 ∧
      (∀ i, i ≤ 3 ∨ 19 < i → u.machine.nr i = s.machine.nr i)) := by sorry

end AdaptiveRefresh.Main.Reduction

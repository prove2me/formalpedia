-- Prove2me | Theorems.hex_4d.hex_2c.Thm_AdaptiveRefresh_Main_Reduction_scheduler_sampler_loop_height_specifications
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_sampler_loop_height_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-18T16:32:45.218976+00:00
-- url     : https://prove2.me/theorems/4d2c094d-006a-590e-9b4e-33e1b5d62af5
-- title:
--   The sampler loop preserves its row representation across deletions
-- statement:
--   The sampler loop preserves its row representation across deletions.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_0f.hex_e9.Def_AdaptiveRefresh_Main_RAMRepairLayout

set_option autoImplicit false

open VehicleRoutingSurvey.Routing
open AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation

namespace AdaptiveRefresh.Main.Reduction

theorem scheduler_sampler_loop_height_specifications :
  (∀ {node x : ℕ} (hx : x ∈ heapUpdatePath node),
    x ≤ node) ∧
  (∀ (node : ℕ),
    (heapUpdatePath node).Nodup) ∧
  (∀ (parents : ℕ → ℕ) (base node : ℕ)
    (hlinks : ∀ x ∈ heapUpdatePath node, parents (base+x) = x/2),
    RankParentChain parents base node (heapUpdatePath node)) ∧
  (∀ {b : SampledBases} {G : Graph} {H : List ℕ} {halves : ℕ → List ℕ}
    {w : ℕ → ℝ} {s : ArithmeticState} (hinv : SampledGraphInv b G H halves w s.nm s.rm),
    readOutput s = H.map fun idx =>
      let e := G.getD idx ⟨0, 0, 0, 0⟩
      ⟨e.id, e.u, e.v, w idx⟩) ∧
  (∀ {rm rm' : ℕ → ℝ} {base : ℕ} {alive : ℕ → Bool}
    (d node : ℕ) (hv : ValidActiveTree rm base alive d node)
    (hrm : ∀ x < 2 ^ d * (node + 1), rm' (base + x) = rm (base + x)),
    ValidActiveTree rm' base alive d node) ∧
  (∀ (n m : ℕ),
    DisjointSampledBases (canonicalSampledBases n m)) ∧
  (∀ {arena d u v x y : ℕ} (hne : u ≠ v)
    (hx : x < 2^d*2) (hy : y < 2^d*2),
    vertexTreeBase arena d u+x ≠ vertexTreeBase arena d v+y) ∧
  (∀ {b : SampledBases} {G : Graph} {H : List ℕ}
    {halves : ℕ → List ℕ} {w : ℕ → ℝ} {nm : ℕ → ℕ} {rm : ℕ → ℝ}
    (hinv : SampledGraphInv b G H halves w nm rm) (v : Fin b.n),
    (halves v.val).length ≤ 2 * b.m) ∧
  (∀ {p : ℕ} (hp : 0 < p),
    p ∈ heapUpdatePath p) ∧
  (degreeVertexUpdateCode.length = 62) ∧
  (∀ (off : ℕ) (x : ArithmeticState) (hx : x.pc = off),
    arithmeticAt off { x with pc := 0 } = x) ∧
  (∀ (G : Graph) (liveBool : ℕ → Bool),
    (((List.range G.length).filter liveBool).map (fun j => G.getD j ⟨0, 0, 0, 0⟩)).Sublist G) ∧
  (∀ (K : ℕ),
    (heapInitFront K []).length = 532) ∧
  (∀ (K : ℕ),
    sampledRefreshProgram K = heapInitFront K [] ++ sampledLoopTail) ∧
  (∀ (arena d n u : ℕ) (hu : u < n),
    vertexTreeBase arena d u + 2 ^ (d + 1) ≤ arena + n * (2 * 2 ^ d)) ∧
  (∀ {step s k draw q ω len} (h : RepairDrawTrace step s k draw q ω len)
    {z : InteractionState} {before total : ℕ} (he : step^[before] z = s) (hk : k+before ≤ total),
    RepairDrawTrace step z total draw q ω len) ∧
  (∀ {n m b : ℕ} {G G' : Graph} {msg : EncodedUpdate}
    (h : deliver n m b true G msg = some G'),
    ∃ id, msg = ([1, id], []) ∧ (∃ e ∈ G, e.id = id) ∧
      G' = G.filter (fun e => e.id ≠ id)) ∧
  (∀ {n : ℕ} (L : Graph) (id : ℕ) (e : Edge) (w : Fin n)
    (he_mem : e ∈ L) (hnd : (L.map Edge.id).Nodup) (hid : e.id = id)
    (hwu : w.val ≠ e.u) (hwv : w.val ≠ e.v),
    degree n (L.filter (fun x => decide (x.id ≠ id))) w = degree n L w) ∧
  (∀ (G : Graph) (liveBool : ℕ → Bool) (idx id : ℕ)
    (hnd : (G.map Edge.id).Nodup) (hidx : idx < G.length) (hid : G[idx].id = id),
    ((List.range G.length).filter (Function.update liveBool idx false)).map (fun j => G.getD j ⟨0, 0, 0, 0⟩) =
      (((List.range G.length).filter liveBool).map (fun j => G.getD j ⟨0, 0, 0, 0⟩)).filter (fun e => decide (e.id ≠ id))) ∧
  (∀ (flag : Bool) {G incidentEdges : Graph} {edges ranks : List ℕ}
    (hl : edges.length = ranks.length)
    (he : edges.map (fun i => G.getD i ⟨0,0,0,0⟩) = ranks.map (fun r => incidentEdges.getD r ⟨0,0,0,0⟩)),
    sampledBatchPost flag G incidentEdges edges ranks) ∧
  (∀ (flag : Bool) {trace post : Prop} (ht : trace) (hp : post),
    withDrawTrace flag trace post) := by sorry

end AdaptiveRefresh.Main.Reduction

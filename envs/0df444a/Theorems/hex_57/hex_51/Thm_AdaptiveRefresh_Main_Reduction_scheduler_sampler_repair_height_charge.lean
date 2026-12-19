-- Prove2me | Theorems.hex_57.hex_51.Thm_AdaptiveRefresh_Main_Reduction_scheduler_sampler_repair_height_charge
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_sampler_repair_height_charge
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-18T16:31:52.43503+00:00
-- url     : https://prove2.me/theorems/5751aaa4-30d5-59b9-ad57-5f929735d804
-- title:
--   A sampler repair charges packed-height changes to draws and work
-- statement:
--   A sampler repair charges packed-height changes to draws and work.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_0f.hex_e9.Def_AdaptiveRefresh_Main_RAMRepairLayout

set_option autoImplicit false
set_option maxRecDepth 4096

open VehicleRoutingSurvey.Routing
open AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation

namespace AdaptiveRefresh.Main.Reduction

theorem scheduler_sampler_repair_height_charge :
  (∀ (K n m T : ℕ) (η : ℝ) (G : Graph) (S : Strategy) (ω : ℕ → ℝ)
    (s : InteractionState) (H : List ℕ) (halves : ℕ → List ℕ) (w : ℕ → ℝ) (liveBool : ℕ → Bool)
    (ref : RefreshState n) (u : Fin n) (score : Fin n → ℝ)
    (hK : 1 ≤ K) (hg : ValidGraph n G) (hm : G.length ≤ m) (hw : ∀ e ∈ G, e.weight = 1)
    (hη : 0 < η) (hdense : n < G.length)
    (hnp : budgetSamplingRate K m η (initialMaxDegree n G) ≠ 1)
    (hω : ∀ i, ω i ∈ Set.Ico (0 : ℝ) 1)
    (hpc : s.machine.pc = 544) (h10 : s.machine.nr 10 = u.val)
    (hinv_base : SampledLoopCore K n m T η G { s with machine := { s.machine with pc := 532 } }
      H halves w liveBool ref)
    (hheap_deg : MaxHeapInv n (2 ^ ((max 2 m).log2 + 1)) (s.machine.nr 136) score s.machine.nm s.machine.rm)
    (hscore_cover : ∀ v : Fin n, v ≠ u →
      (∀ x ∈ halves u.val,
        let idx := s.machine.nm ((canonicalSampledBases n m).halfEdgeIdxBase + x)
        (G.getD idx ⟨0, 0, 0, 0⟩).u ≠ v.val ∧ (G.getD idx ⟨0, 0, 0, 0⟩).v ≠ v.val) →
      score v = if η * initialMaxDegree n G / 2 < |degree n ref.H v - degree n ref.live v| then 1 else 0),
    let d := (max 2 m).log2 + 1
    let p := budgetSamplingRate K m η (initialMaxDegree n G)
    let len := (incident ref.live u.val).length
    let drawCtr := ω s.history.2.2.length
    let drawsGap := GuardedGapCollector.draws (1 - p) ω (s.history.2.2.length + 1) len
    let selected := gapSelect (1 - p) ω (s.history.2.2.length + 1) 0 len
    let stepDeg := (d + 1) * (5 * d + 10) + 15 * (d + 1) + 32
    let workBound := 1 + (30 * (d + 1) + 9 * d + 52) +
      (6 * (halves u.val).length + (d + 1) * (5 * d + 10) + 25) + 3 +
      ((5 + 93 * (halves u.val).length) + 5 +
        (19 + 18 * (m.log2 + 1)) * (selected.length + 1) + 5 +
        (1 + selected.length * (87 + 9 * d + (d + 1) * (5 * d + 10))) + 1) +
      1 + (stepDeg + (2 * stepDeg + 10) * ((halves u.val).length + selected.length) + 6) + 1
    ∃ k ≤ workBound, RepairDrawTrace (onlineStep (RAMImplementation.sampledRefreshProgram K) n m 0 T η G true S ω) s k s.history.2.2.length (1-p) ω len ∧ ∃ H' halves' w', ∃ est' : Fin n → ℝ, ∃ H_rem selectedEdges : List ℕ,
      let t := (onlineStep (RAMImplementation.sampledRefreshProgram K) n m 0 T η G true S ω)^[k] s
      let ref' := { ref with
        H := readOutput t.machine
        estimated := est' }
      SampledLoopInv K n m T η G t H' halves' w' liveBool ref' ∧
      t.work = s.work + k ∧
      t.history.1 = s.history.1 ∧ t.history.2.1 = s.history.2.1 ∧
      t.history.2.2.length = s.history.2.2.length + (1 + drawsGap) ∧
      t.outputs = s.outputs ∧ t.message = s.message ∧
      H'.Perm (H_rem ++ selectedEdges) ∧
      H_rem.Perm (H.filter (fun idx =>
        let e := G.getD idx ⟨0, 0, 0, 0⟩; e.u ≠ u.val ∧ e.v ≠ u.val)) ∧
      selectedEdges.length = selected.length ∧
      (selectedEdges.map (fun i => G.getD i ⟨0,0,0,0⟩) =
        selected.map (fun r => (incident ref.live u.val).getD r ⟨0,0,0,0⟩)) ∧
      (∀ idx ∈ selectedEdges, idx < G.length ∧ liveBool idx = true ∧
        let e := G.getD idx ⟨0, 0, 0, 0⟩; e.u = u.val ∨ e.v = u.val) ∧
      (est' = (contract u true false drawCtr ref).estimated) ∧
      H.length ≤ t.machine.nm 0+2*k) := by sorry

end AdaptiveRefresh.Main.Reduction

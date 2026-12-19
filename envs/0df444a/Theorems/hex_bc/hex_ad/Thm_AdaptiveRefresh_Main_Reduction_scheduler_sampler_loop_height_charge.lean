-- Prove2me | Theorems.hex_bc.hex_ad.Thm_AdaptiveRefresh_Main_Reduction_scheduler_sampler_loop_height_charge
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_sampler_loop_height_charge
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-18T16:33:44.775025+00:00
-- url     : https://prove2.me/theorems/bcad290a-c730-5137-b9f6-75fd62637ddf
-- title:
--   One sampler loop iteration bounds changes in packed output height
-- statement:
--   One sampler loop iteration bounds changes in packed output height.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_0f.hex_e9.Def_AdaptiveRefresh_Main_RAMRepairLayout

set_option autoImplicit false
set_option maxRecDepth 4096

open VehicleRoutingSurvey.Routing
open AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation

namespace AdaptiveRefresh.Main.Reduction

theorem scheduler_sampler_loop_height_charge :
  (∀ (withEdges withTrace : Bool) (K n m T : ℕ) (η : ℝ) (G : Graph) (S : Strategy) (ω : ℕ → ℝ)
    (s : InteractionState) (H : List ℕ) (halves : ℕ → List ℕ) (w : ℕ → ℝ) (liveBool : ℕ → Bool)
    (ref : RefreshState n)
    (hK : 1 ≤ K) (hg : ValidGraph n G) (hm : G.length ≤ m) (hw : ∀ e ∈ G, e.weight = 1)
    (hη : 0 < η) (hdense : n < G.length)
    (hnp : budgetSamplingRate K m η (initialMaxDegree n G) ≠ 1)
    (hω : ∀ i, ω i ∈ Set.Ico (0 : ℝ) 1)
    (hinv : SampledLoopInv K n m T η G s H halves w liveBool ref)
    (houts : s.outputs.length = ref.deletions),
    let d := (max 2 m).log2 + 1
    let Δ := initialMaxDegree n G
    let p := budgetSamplingRate K m η Δ
    let stepDeg := (d + 1) * (5 * d + 10) + 15 * (d + 1) + 32
    let P := sampledRefreshProgram K
    match counterChoice Δ false ref with
    | some u =>
      let len := (incident ref.live u.val).length
      let drawCtr := ω s.history.2.2.length
      let drawsGap := GuardedGapCollector.draws (1 - p) ω (s.history.2.2.length + 1) len
      let selected := gapSelect (1 - p) ω (s.history.2.2.length + 1) 0 len
      let wb := 8 + (1 + (30 * (d + 1) + 9 * d + 52) +
        (6 * (halves u.val).length + (d + 1) * (5 * d + 10) + 25) + 3 +
        ((5 + 93 * (halves u.val).length) + 5 +
          (19 + 18 * (m.log2 + 1)) * (selected.length + 1) + 5 +
          (1 + selected.length * (87 + 9 * d + (d + 1) * (5 * d + 10))) + 1) +
        1 + (stepDeg + (2 * stepDeg + 10) * ((halves u.val).length + selected.length) + 6) + 1)
      ∃ k ≤ wb, ∃ H' halves' w', ∃ est' : Fin n → ℝ, ∃ H_rem selectedEdges : List ℕ,
        let t := (onlineStep P n m 0 T η G true S ω)^[k] s
        let ref' := { ref with H := readOutput t.machine, estimated := est' }
        SampledLoopInv K n m T η G t H' halves' w' liveBool ref' ∧
        t.work = s.work + k ∧ t.outputs = s.outputs ∧ t.message = s.message ∧
        t.history.1 = s.history.1 ∧ t.history.2.1 = s.history.2.1 ∧
        t.history.2.2.length = s.history.2.2.length + (1 + drawsGap) ∧
        H'.Perm (H_rem ++ selectedEdges) ∧
        H_rem.Perm (H.filter (fun idx =>
          let e := G.getD idx ⟨0, 0, 0, 0⟩; e.u ≠ u.val ∧ e.v ≠ u.val)) ∧
        withDrawTrace withTrace (RepairDrawTrace (onlineStep P n m 0 T η G true S ω) s k s.history.2.2.length (1-p) ω len)
                  (sampledBatchPost withEdges G (incident ref.live u.val) selectedEdges selected) ∧
        (∀ idx ∈ selectedEdges, idx < G.length ∧ liveBool idx = true ∧
          let e := G.getD idx ⟨0, 0, 0, 0⟩; e.u = u.val ∨ e.v = u.val) ∧
        est' = (contract u true false drawCtr ref).estimated ∧ H.length ≤ t.machine.nm 0+2*k
    | none => match degreeChoice η Δ ref with
      | some u =>
        let len := (incident ref.live u.val).length
        let drawCtr := ω s.history.2.2.length
        let drawsGap := GuardedGapCollector.draws (1 - p) ω (s.history.2.2.length + 1) len
        let selected := gapSelect (1 - p) ω (s.history.2.2.length + 1) 0 len
        let wb := 8 + (1 + (30 * (d + 1) + 9 * d + 52) +
          (6 * (halves u.val).length + (d + 1) * (5 * d + 10) + 25) + 3 +
          ((5 + 93 * (halves u.val).length) + 5 +
            (19 + 18 * (m.log2 + 1)) * (selected.length + 1) + 5 +
            (1 + selected.length * (87 + 9 * d + (d + 1) * (5 * d + 10))) + 1) +
          1 + (stepDeg + (2 * stepDeg + 10) * ((halves u.val).length + selected.length) + 6) + 1)
        ∃ k ≤ wb, ∃ H' halves' w', ∃ est' : Fin n → ℝ, ∃ H_rem selectedEdges : List ℕ,
          let t := (onlineStep P n m 0 T η G true S ω)^[k] s
          let ref' := { ref with H := readOutput t.machine, estimated := est' }
          SampledLoopInv K n m T η G t H' halves' w' liveBool ref' ∧
          t.work = s.work + k ∧ t.outputs = s.outputs ∧ t.message = s.message ∧
          t.history.1 = s.history.1 ∧ t.history.2.1 = s.history.2.1 ∧
          t.history.2.2.length = s.history.2.2.length + (1 + drawsGap) ∧
          H'.Perm (H_rem ++ selectedEdges) ∧
          H_rem.Perm (H.filter (fun idx =>
            let e := G.getD idx ⟨0, 0, 0, 0⟩; e.u ≠ u.val ∧ e.v ≠ u.val)) ∧
          withDrawTrace withTrace (RepairDrawTrace (onlineStep P n m 0 T η G true S ω) s k s.history.2.2.length (1-p) ω len)
                  (sampledBatchPost withEdges G (incident ref.live u.val) selectedEdges selected) ∧
          (∀ idx ∈ selectedEdges, idx < G.length ∧ liveBool idx = true ∧
            let e := G.getD idx ⟨0, 0, 0, 0⟩; e.u = u.val ∨ e.v = u.val) ∧
          est' = (contract u false false drawCtr ref).estimated ∧ H.length ≤ t.machine.nm 0+2*k
      | none =>
        ∃ ky ≤ 8,
          let sY := (onlineStep P n m 0 T η G true S ω)^[ky] s
          let next := onlineStep P n m 0 T η G true S ω sY
          sY.work = s.work + ky ∧ sY.history = s.history ∧ sY.G = s.G ∧
          sY.outputs = s.outputs ∧ sY.message = s.message ∧
          next.outputs = s.outputs ++ [⟨ref.live, ref.H, sY.work + 1⟩] ∧
          (if T ≤ ref.deletions ∨ deliver n m 0 true ref.live (S (queryPacket sY)) = none then
            next.done = true
          else
            ∃ (id idx : ℕ) (e : Edge) (hu : e.u < n),
              S (queryPacket sY) = ([1, id], []) ∧ e ∈ ref.live ∧ e.id = id ∧
              ∃ hidx : idx < G.length, G[idx] = e ∧ liveBool idx = true ∧
              let live' := ref.live.filter (fun x => decide (x.id ≠ id))
              let liveBool' := Function.update liveBool idx false
              let u : Fin n := ⟨e.u, hu⟩
              let len := (incident live' u.val).length
              let drawCtr := ω s.history.2.2.length
              let drawsGap := GuardedGapCollector.draws (1 - p) ω (s.history.2.2.length + 1) len
              let selected := gapSelect (1 - p) ω (s.history.2.2.length + 1) 0 len
              let wb := (6 * (2 * (d + 1)) + 22) + (4 + stepDeg) +
                (1 + (30 * (d + 1) + 9 * d + 52) +
                  (6 * (halves u.val).length + (d + 1) * (5 * d + 10) + 25) + 3 +
                  ((5 + 93 * (halves u.val).length) + 5 +
                    (19 + 18 * (m.log2 + 1)) * (selected.length + 1) + 5 +
                    (1 + selected.length * (87 + 9 * d + (d + 1) * (5 * d + 10))) + 1) +
                  1 + (stepDeg + (2 * stepDeg + 10) * ((halves u.val).length + selected.length) + 6) + 1)
              ∃ k ≤ wb, ∃ H' halves' w', ∃ est' : Fin n → ℝ, ∃ H_rem selectedEdges : List ℕ,
                let t := (onlineStep P n m 0 T η G true S ω)^[k] next
                let ref' := { ref with live := live', H := readOutput t.machine, estimated := est', deletions := ref.deletions + 1 }
                SampledLoopInv K n m T η G t H' halves' w' liveBool' ref' ∧
                t.work = next.work + k ∧ t.outputs = next.outputs ∧
                t.history.2.2.length = s.history.2.2.length + (1 + drawsGap) ∧
                H'.Perm (H_rem ++ selectedEdges) ∧
                H_rem.Perm (H.filter (fun idx =>
                  let e := G.getD idx ⟨0, 0, 0, 0⟩; e.u ≠ u.val ∧ e.v ≠ u.val)) ∧
                withDrawTrace withTrace (RepairDrawTrace (onlineStep P n m 0 T η G true S ω) next k s.history.2.2.length (1-p) ω len)
                  (sampledBatchPost withEdges G (incident live' u.val) selectedEdges selected) ∧
                (∀ idx ∈ selectedEdges, idx < G.length ∧ liveBool' idx = true ∧
                  let e := G.getD idx ⟨0, 0, 0, 0⟩; e.u = u.val ∨ e.v = u.val) ∧
                est' = (contract u false false drawCtr { ref with live := live', deletions := ref.deletions + 1 }).estimated ∧
                H.length ≤ t.machine.nm 0+2*k)) := by sorry

end AdaptiveRefresh.Main.Reduction

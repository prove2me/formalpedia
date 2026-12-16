-- Prove2me | Theorems.hex_64.hex_21.Thm_AdaptiveRefresh_Main_Reduction_scheduler_initial_emit_field_specifications
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_initial_emit_field_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-16T11:47:37.673762+00:00
-- url     : https://prove2.me/theorems/6421bcdb-00c1-55dc-b513-df62f22319d0
-- title:
--   The first-report emitter copies parent labels and writes exactly the live edge fields
-- statement:
--   The field loops preserve the other addresses and leave the packed output cursor at the end of the emitted rows.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_92.hex_a1.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialEmitFields

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1100000
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

open private initialReadEdge from Definitions.hex_92.hex_a1.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialEmitFields
open private initialWriteEdge from Definitions.hex_92.hex_a1.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialEmitFields
open private initialOutputSetup from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
open private writeInitialLabels from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
open private writeInitialEdges from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram

theorem scheduler_initial_emit_field_specifications :
  (∀ (n : ℕ),
    3*n = n+n+n) ∧
  (∀ (P pre post : OnlineProgram) (n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = embedCoreBlock pre initialOutputSetup post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (one : s.machine.nr 9 = 1),
    let r := Function.update (Function.update (Function.update (Function.update (Function.update (Function.update
      (Function.update s.machine.nr 8 0) 53 (s.machine.nr 52-1)) 60 (s.machine.nr 55))
      28 (s.machine.nr 51+s.machine.nr 12)) 30 (s.machine.nr 54+s.machine.nr 12)) 62 0) 1 (s.machine.nr 52+1)
    (onlineStep P n m 0 T ε G false S ω)^[7] s =
      {s with machine := {s.machine with pc := pre.length+initialOutputSetup.length,nr := r},work := s.work+7}) ∧
  (∀ (s : ArithmeticState)
    (pc : s.pc = 0) (live : s.halted = false) (zero : s.nr 8 = 0)
    (stride : 0 < s.nr 12)
    (separate : ∀ i < 3*s.nr 50, ∀ j < 3*s.nr 50, s.nr 28+s.nr 12*i ≠ s.nr 30+s.nr 12*j),
    let ticks := 21*s.nr 50+7
    let t := (arithmeticStep (writeInitialLabels 0))^[ticks] s
    t.pc = (writeInitialLabels 0).length ∧ t.halted = false ∧
      t.nr 28 = s.nr 28+s.nr 12*(3*s.nr 50) ∧ t.nr 30 = s.nr 30+s.nr 12*(3*s.nr 50) ∧
      t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ i < 3*s.nr 50, t.nm (s.nr 30+s.nr 12*i) = s.nm (s.nr 28+s.nr 12*i)) ∧
      (∀ a, (∀ i < 3*s.nr 50, a ≠ s.nr 30+s.nr 12*i) → t.nm a = s.nm a) ∧
      t.nr 8 = 0 ∧ t.nr 9 = 1 ∧ (∀ j, j ∉ ([8,9,13,25,28,30] : List ℕ) → t.nr j = s.nr j)) ∧
  (∀ (bank : ℕ → ℕ) (dst stride : ℕ) (row : Edge) (address : ℕ)
    (separate : ∀ k < 3, address ≠ dst+stride*k),
    initialWriteEdge bank dst stride row address = bank address) ∧
  (∀ (bank : ℕ → ℕ) (dst stride : ℕ)
    (positive : 0 < stride) (row : Edge) (unit : row.weight = 1),
    initialReadEdge (initialWriteEdge bank dst stride row) dst stride = row) ∧
  (∀ (s : ArithmeticState) (rows : Graph) (good : Edge → Bool)
    (pc : s.pc = 0) (live : s.halted = false) (count : s.nr 50 = rows.length)
    (zero : s.nr 8 = 0) (one : s.nr 9 = 1) (stride : 0 < s.nr 12)
    (source : ∀ i e, rows[i]? = some e → initialReadEdge s.nm (s.nr 28+s.nr 12*(3*i)) (s.nr 12) = e)
    (flags : ∀ e ∈ rows, good e = true ↔ s.nm (contextAddress (s.nr 2) (s.nr 46) (s.nr 56+e.id)) = 0)
    (sourceSeparate : ∀ i j, s.nr 28+s.nr 12*i ≠ s.nr 30+s.nr 12*j)
    (flagSeparate : ∀ e ∈ rows, ∀ j, contextAddress (s.nr 2) (s.nr 46) (s.nr 56+e.id) ≠ s.nr 30+s.nr 12*j),
    ∃ ticks ≤ (4*s.nr 2+29)*rows.length+1,
      let t := (arithmeticStep (writeInitialEdges 0))^[ticks] s
      let kept := rows.filter good
      t.pc = (writeInitialEdges 0).length ∧ t.halted = false ∧
      t.nr 28 = s.nr 28+s.nr 12*(3*rows.length) ∧ t.nr 30 = s.nr 30+s.nr 12*(3*kept.length) ∧
      t.nr 47 = s.nr 47+kept.length ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ i e, kept[i]? = some e → initialReadEdge t.nm (s.nr 30+s.nr 12*(3*i)) (s.nr 12) = e) ∧
      (∀ address, (∀ j < 3*kept.length, address ≠ s.nr 30+s.nr 12*j) → t.nm address = s.nm address) ∧
      t.nr 1 = s.nr 1 ∧ t.nr 8 = 0 ∧
      (∀ j, j = 2 ∨ 9 ≤ j →
        j ∉ ([13,14,15,28,30,47,48,50] : List ℕ) → t.nr j = s.nr j)) := by sorry

end AdaptiveRefresh.Main.Reduction

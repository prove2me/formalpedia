-- Prove2me | Theorems.hex_c1.hex_41.Thm_AdaptiveRefresh_Main_Reduction_scheduler_initial_emit_birth_specifications
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_initial_emit_birth_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-16T12:35:55.113728+00:00
-- url     : https://prove2.me/theorems/c141594b-679d-55b2-aba8-4930a9ded70c
-- title:
--   The first-report emitter writes each surviving birth and skips the others
-- statement:
--   The directory lookup selects an incarnation. The write handler emits its packed birth and returns to the scan with the stated work bound.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_15.hex_29.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialBirthPacket

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1100000
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

open private initialReadEdge from Definitions.hex_92.hex_a1.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialEmitFields
open private initialBirthPacket from Definitions.hex_15.hex_29.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialBirthPacket
open private writeInitialBirth from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
open private emitInitialBirth from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram

theorem scheduler_initial_emit_birth_specifications :
  (∀ (P pre post : OnlineProgram) (again n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (labels edges : Graph) (good : Edge → Bool)
    (layout : P = pre++(writeInitialBirth pre.length again).map .core++post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (zero : s.machine.nr 8 = 0) (positive : 0 < s.machine.nr 12)
    (parents : s.machine.nr 10 = labels.length) (nrEdges : s.machine.nr 11 = edges.length)
    (data : ∀ i e, (labels++edges)[i]? = some e →
      initialReadEdge s.machine.nm (s.machine.nr 28+s.machine.nr 12*(3*i)) (s.machine.nr 12) = e)
    (flags : ∀ e ∈ edges, good e = true ↔ s.machine.nm
      (contextAddress (s.machine.nr 2) (s.machine.nr 46) (s.machine.nr 56+e.id)) = 0)
    (apart : ∀ i j, s.machine.nr 28+s.machine.nr 12*i ≠ s.machine.nr 30+s.machine.nr 12*j)
    (flagApart : ∀ e ∈ edges, ∀ i, contextAddress (s.machine.nr 2) (s.machine.nr 46) (s.machine.nr 56+e.id) ≠
      s.machine.nr 30+s.machine.nr 12*i),
    let packet := initialBirthPacket (s.machine.nr 27) labels (edges.filter good)
    ∃ ticks ≤ (4*s.machine.nr 2+35)*(2+labels.length+edges.length)+1,
      let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
      t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.pc = again ∧ t.machine.halted = false ∧
      t.machine.nr 28 = s.machine.nr 28+s.machine.nr 12*(3*(labels.length+edges.length)) ∧
      t.machine.nr 30 = s.machine.nr 30+s.machine.nr 12*(3*packet.length) ∧
      t.machine.nr 62 = s.machine.nr 62+packet.length ∧ t.machine.rm = s.machine.rm ∧
      (∀ i e, packet[i]? = some e →
        initialReadEdge t.machine.nm (s.machine.nr 30+s.machine.nr 12*(3*i)) (s.machine.nr 12) = e) ∧
      (∀ address, (∀ i < 3*packet.length, address ≠ s.machine.nr 30+s.machine.nr 12*i) →
        t.machine.nm address = s.machine.nm address) ∧
      t.machine.nr 1 = s.machine.nr 1 ∧ t.machine.nr 9 = 1 ∧
      (∀ j ∈ ([2,12,51,52,53,54,55,56,59,60] : List ℕ), t.machine.nr j = s.machine.nr j)) ∧
  (∀ (P pre post : OnlineProgram) (again n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre++(emitInitialBirth pre.length again).map .core++post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (one : s.machine.nr 9 = 1),
    ∃ birthPre birthPost skipPre : OnlineProgram,
      P = birthPre++(writeInitialBirth birthPre.length again).map .core++birthPost ∧
      P = embedCoreBlock skipPre skipBirthPayloadCode (.core (.jump again)::post) ∧
      let stamp := s.machine.nr 53
      let desired := s.machine.nm (contextAddress (s.machine.nr 2) (s.machine.nr 52) (s.machine.nr 56+s.machine.nr 27))
      let ticks := 4*s.machine.nr 2+12+(if stamp ≤ desired then 4 else 3)
      let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
      t = {s with machine := t.machine,work := s.work+ticks} ∧
      t.machine.pc = (if stamp = desired then birthPre.length else skipPre.length) ∧ t.machine.halted = false ∧
      t.machine.nr 46 = stamp ∧ t.machine.nr 53 = stamp-1 ∧ t.machine.nr 8 = 0 ∧
      t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
      (∀ j, (j = 1 ∨ j = 2 ∨ 9 ≤ j) → j ≠ 46 → j ≠ 48 → j ≠ 53 → t.machine.nr j = s.machine.nr j)) := by sorry

end AdaptiveRefresh.Main.Reduction

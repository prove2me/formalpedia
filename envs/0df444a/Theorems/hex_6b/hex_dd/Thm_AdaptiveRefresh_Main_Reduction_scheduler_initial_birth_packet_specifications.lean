-- Prove2me | Theorems.hex_6b.hex_dd.Thm_AdaptiveRefresh_Main_Reduction_scheduler_initial_birth_packet_specifications
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_initial_birth_packet_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-16T12:16:09.466483+00:00
-- url     : https://prove2.me/theorems/6bdda490-df4c-59ac-bc31-a3f4bcef656c
-- title:
--   The arithmetic birth writer emits exactly the packed initial sampler packet
-- statement:
--   The birth writer emits both headers, the parent labels and precisely the unflagged edges while preserving its memory frame.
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
open private writeInitialBirthData from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram

theorem scheduler_initial_birth_packet_specifications :
  (∀ {a b : ℕ → ℕ} {dst stride : ℕ}
    (same : ∀ j < 3, a (dst+stride*j) = b (dst+stride*j)),
    initialReadEdge a dst stride = initialReadEdge b dst stride) ∧
  (∀ (base : ℕ),
    (writeInitialBirthData 0).map (relocateBranch base) = writeInitialBirthData base) ∧
  (∀ (s : ArithmeticState) (labels edges : Graph) (good : Edge → Bool)
    (pc : s.pc = 0) (live : s.halted = false) (zero : s.nr 8 = 0) (positive : 0 < s.nr 12)
    (parents : s.nr 10 = labels.length) (nrEdges : s.nr 11 = edges.length)
    (data : ∀ i e, (labels++edges)[i]? = some e →
      initialReadEdge s.nm (s.nr 28+s.nr 12*(3*i)) (s.nr 12) = e)
    (flags : ∀ e ∈ edges, good e = true ↔ s.nm (contextAddress (s.nr 2) (s.nr 46) (s.nr 56+e.id)) = 0)
    (apart : ∀ i j, s.nr 28+s.nr 12*i ≠ s.nr 30+s.nr 12*j)
    (flagApart : ∀ e ∈ edges, ∀ i, contextAddress (s.nr 2) (s.nr 46) (s.nr 56+e.id) ≠ s.nr 30+s.nr 12*i),
    let packet := initialBirthPacket (s.nr 27) labels (edges.filter good)
    ∃ ticks ≤ (4*s.nr 2+35)*(2+labels.length+edges.length),
      let t := (arithmeticStep (writeInitialBirthData 0))^[ticks] s
      t.pc = (writeInitialBirthData 0).length ∧ t.halted = false ∧
      t.nr 28 = s.nr 28+s.nr 12*(3*(labels.length+edges.length)) ∧
      t.nr 30 = s.nr 30+s.nr 12*(3*packet.length) ∧ t.nr 62 = s.nr 62+packet.length ∧
      t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ i e, packet[i]? = some e → initialReadEdge t.nm (s.nr 30+s.nr 12*(3*i)) (s.nr 12) = e) ∧
      (∀ address, (∀ i < 3*packet.length, address ≠ s.nr 30+s.nr 12*i) → t.nm address = s.nm address) ∧
      t.nr 1 = s.nr 1 ∧ t.nr 9 = 1 ∧
      (∀ j ∈ ([2,12,51,52,53,54,55,56,59,60] : List ℕ), t.nr j = s.nr j)) := by sorry

end AdaptiveRefresh.Main.Reduction

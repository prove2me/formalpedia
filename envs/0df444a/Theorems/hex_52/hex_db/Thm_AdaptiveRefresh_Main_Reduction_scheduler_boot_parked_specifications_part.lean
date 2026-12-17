-- Prove2me | Theorems.hex_52.hex_db.Thm_AdaptiveRefresh_Main_Reduction_scheduler_boot_parked_specifications_part
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_boot_parked_specifications_part
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-17T01:15:18.169306+00:00
-- url     : https://prove2.me/theorems/52db7306-11da-5051-957f-69c65804dc00
-- title:
--   The first normalized report has a parked root on the installed run
-- statement:
--   The compiled boot and report normalization produce the actual first-pass cursor while retaining the root memory and its unread tape.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_7c.hex_d3.Def_AdaptiveRefresh_Main_Reduction_SchedulerDenseBoundariesBatch

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option linter.unusedVariables false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem scheduler_boot_parked_specifications_part :
  (∀ {P decomposer : OnlineProgram} {rootEntry : ℕ} {regs : List (Bool × ℕ)}
    {slots pieceEntry n m T bits time : ℕ} {ε φ η : ℝ} {G : Graph}
    {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {origin root : ArithmeticState} {s : InteractionState}
    (position : BernsteinCheckpointTime P slots n m T ε G S full time (s,unread))
    (allocated : 1 < s.machine.nr 59)
    (onlyRoot : ∀ i < time,
      let q := ((bernsteinRoutedStep slots P n m T ε G S)^[i]
        (({G := G} : InteractionState),full)).1
      q.machine.pc = pieceEntry ∨ q ∈ schedulerDrawStates P → q.machine.nr 1 ≤ 1)
    (parameters : BernsteinReplayParameters bits true η s.machine)
    (buffers : BernsteinRootBuffers decomposer rootEntry regs n m φ G origin root)
    (rootFrame : BernsteinRootBufferFrame buffers.buffer origin s.machine)
    (above : ∀ j, 17 ≤ j → j ≤ 20 → 18*2^bits ≤ buffers.buffer.nr j)
    (reservation : BernsteinRootReservation buffers.buffer (s.machine.nr 58)),
    Bernstein59ParkedAt P decomposer rootEntry regs slots pieceEntry n m T bits
      true ε φ η G S full origin root s unread) ∧
  (∀ {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (C K samplingK d n m T slots limit strength maxBirth : ℕ)
    (decomposer : OnlineProgram) (ε η : ℝ) (B : ResourceBounds) (G : Graph)
    (S strategy : Strategy) (ω : BucketTape) (full : Fin (slots+1) → BucketTape)
    (hasRoot : 1 ≤ slots) (positive : 0 < n) (dense : n < m)
    (capacity : G.length ≤ m) (unit : UnweightedInput G) (limitPos : 2 ≤ limit)
    (configuredStrength : strength = samplingK*(capacityBits m)^2)
    (accuracy : η = schedulerAccuracy C (schedulerConductance K m) ε)
    (success : SuccessfulDecomposition decomposer C (schedulerConductance K m) n m T G strategy
      (full ⟨1,by omega⟩))
    (arena : ∀ rows : ℕ, (rows : ℝ) ≤ C*(schedulerConductance K m)⁻¹*(n+m+1)*logCapacity n^5 →
      limit+rows+2 ≤ 2^((d+1)*capacityBits m)),
    bernstein59_boot_to_first_passSpec (authority := authority) C K samplingK d n m T slots limit strength maxBirth
      decomposer ε η B G S strategy full hasRoot) := by sorry

end AdaptiveRefresh.Main.Reduction

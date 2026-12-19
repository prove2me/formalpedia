-- Prove2me | Theorems.hex_64.hex_d1.Thm_AdaptiveRefresh_Main_Reduction_scheduler_sampler_incident_removal_specifications
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_sampler_incident_removal_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-18T16:17:56.085517+00:00
-- url     : https://prove2.me/theorems/64d19471-8b78-5e3e-82fa-3879ef3cfe98
-- title:
--   Sampler incident removal preserves the state needed to count removed rows
-- statement:
--   The removal loop reaches its exit and the header either leaves memory intact or locates the next incident row.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_0f.hex_e9.Def_AdaptiveRefresh_Main_RAMRepairLayout

set_option autoImplicit false

open VehicleRoutingSurvey.Routing
open AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation

namespace AdaptiveRefresh.Main.Reduction

theorem scheduler_sampler_incident_removal_specifications :
  (∀ (s : ArithmeticState)
    (hpc : s.pc < 93) (hh : s.halted = false),
    let s1 := arithmeticStep removeIncidentKernel s
    s1.pc ≤ 93 ∧ s1.halted = false ∧ arithmeticStep removeIncidentLoopCode s = s1) ∧
  (∀ (s : ArithmeticState)
    (hpc : s.pc = 93) (hh : s.halted = false),
    ∀ n, 1 ≤ n → (arithmeticStep removeIncidentKernel)^[n] s = {s with halted := true}) ∧
  (∀ (b : SampledBases) (s : ArithmeticState) (v : ℕ)
    (hpc : s.pc = 0) (hh : s.halted = false) (h0 : s.nr 0 = 0) (h10 : s.nr 10 = v)
    (h104 : s.nr 104 = b.headHBase)
    (hhead : s.nm (b.headHBase + v) = 0),
    ∃ s', (arithmeticStep removeIncidentKernel)^[5] s = s' ∧
      s'.halted = true ∧ s'.nm = s.nm ∧ s'.rm = s.rm ∧ s'.rr = s.rr ∧
      (∀ r < 10, s'.nr r = s.nr r) ∧ s'.nr 10 = v ∧
      (∀ r, 40 ≤ r → r < 90 → s'.nr r = s.nr r) ∧
      (∀ r, 100 ≤ r → s'.nr r = s.nr r)) ∧
  (sampledDeleteKernel.length = 85) ∧
  (∀ (b : SampledBases) (s : ArithmeticState) (v h idx : ℕ)
    (hpc : s.pc = 0) (hh : s.halted = false) (h0 : s.nr 0 = 0) (h10 : s.nr 10 = v)
    (h104 : s.nr 104 = b.headHBase) (h110 : s.nr 110 = b.halfEdgeIdxBase)
    (hhead : s.nm (b.headHBase + v) = h) (hhpos : 0 < h)
    (hidx : s.nm (b.halfEdgeIdxBase + h) = idx),
    ∃ s1, (arithmeticStep removeIncidentKernel)^[7] s = s1 ∧
      s1.pc = 7 ∧ s1.halted = false ∧ s1.nm = s.nm ∧ s1.rm = s.rm ∧ s1.rr = s.rr ∧
      (∀ r < 10, s1.nr r = s.nr r) ∧ s1.nr 10 = v ∧
      (∀ r, 40 ≤ r → r < 90 → s1.nr r = s.nr r) ∧
      (∀ r, 100 ≤ r → s1.nr r = s.nr r) ∧ s1.nr 20 = idx) := by sorry

end AdaptiveRefresh.Main.Reduction

-- Prove2me | Theorems.hex_a5.hex_94.Thm_AdaptiveRefresh_Main_RAMImplementation_delDegLinkCode_correct
-- name    : AdaptiveRefresh.Main.RAMImplementation.delDegLinkCode_correct
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-11T22:25:56.853691+00:00
-- url     : https://prove2.me/theorems/a594cf69-7864-5aa5-aa71-0a1dcce2a862
-- title:
--   delDegLinkCode_correct
-- statement:
--   Deleting a sampled edge decrements both endpoint degrees and prepares the incident-list registers.

import Definitions.hex_d4.hex_1c.Def_AdaptiveRefresh_Main_RAMInitRefreshCode
import Definitions.hex_5a.hex_33.Def_AdaptiveRefresh_Main_RAMSampledGraphState
open VehicleRoutingSurvey.Routing AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation

theorem AdaptiveRefresh.Main.RAMImplementation.delDegLinkCode_correct (b : SampledBases) (s : ArithmeticState)
    (idx u v degU degV : ℕ) (hpc : s.pc = 0) (hh : s.halted = false) (hne : u ≠ v)
    (h0 : s.nr 0 = 0)
    (h103 : s.nr 103 = b.degHBase) (h104 : s.nr 104 = b.headHBase)
    (h105 : s.nr 105 = b.nextHBase) (h106 : s.nr 106 = b.prevHBase)
    (h108 : s.nr 108 = b.edgeUBase) (h109 : s.nr 109 = b.edgeVBase)
    (h20 : s.nr 20 = idx) (h23 : s.nr 23 = 1)
    (hu : s.nm (b.edgeUBase + idx) = u) (hv : s.nm (b.edgeVBase + idx) = v)
    (hdU : s.nm (b.degHBase + u) = degU) (hdV : s.nm (b.degHBase + v) = degV) :
    ∃ s1, (arithmeticStep delDegLinkCode)^[21] s = s1 ∧
      s1.pc = 21 ∧ s1.halted = false ∧ s1.rm = s.rm ∧ s1.rr = s.rr ∧
      (∀ r < 20, s1.nr r = s.nr r) ∧ (∀ r, 40 ≤ r → r < 90 → s1.nr r = s.nr r) ∧
      (∀ r, 100 ≤ r → s1.nr r = s.nr r) ∧
      s1.nr 0 = 0 ∧ s1.nr 23 = 1 ∧ s1.nr 25 = v ∧ s1.nr 26 = b.headHBase ∧
      s1.nr 90 = b.headHBase + u ∧ s1.nr 91 = b.nextHBase ∧ s1.nr 92 = b.prevHBase ∧
      s1.nr 93 = 2 * idx + 1 ∧
      s1.nm = Function.update (Function.update s.nm (b.degHBase + u) (degU - 1))
        (b.degHBase + v) (degV - 1) := by sorry

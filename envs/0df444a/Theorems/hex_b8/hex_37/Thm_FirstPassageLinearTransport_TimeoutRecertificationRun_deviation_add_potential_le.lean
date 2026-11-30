-- Prove2me | Theorems.hex_b8.hex_37.Thm_FirstPassageLinearTransport_TimeoutRecertificationRun_deviation_add_potential_le
-- name    : FirstPassageLinearTransport.TimeoutRecertificationRun.deviation_add_potential_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T12:19:15.926638+00:00
-- url     : https://prove2.me/theorems/b837218d-9474-5678-8469-b6dfea48b3fc
-- title:
--   Timeout Recertification Run: deviation add potential le
-- statement:
--   Every timeout run lies in one common interval around the linear-drift
--   center `(M+1)-q`.
--
--   Source: https://github.com/shaikidris/FirstPassageLinearTransport-Palomar/blob/39a6ba1940a1523e7491e32889f61afd235bb8df/FirstPassageLinearTransport/TimeoutTimeSupport.lean#L309-L510
-- source:
--   https://github.com/shaikidris/FirstPassageLinearTransport-Palomar/blob/39a6ba1940a1523e7491e32889f61afd235bb8df/FirstPassageLinearTransport/TimeoutTimeSupport.lean#L309-L510

import Definitions.hex_43.hex_a3.Def_FirstPassageLinearTransport_TimeoutRun
import Definitions.hex_61.hex_88.Def_FirstPassageLinearTransport_ShrinkingSchedules
import Definitions.hex_5a.hex_1f.Def_FirstPassageLinearTransport_TimeoutTimeSupport
import Theorems.hex_34.hex_9e.Thm_FirstPassageLinearTransport_ShrinkingRecertificationRun_deviation_add_potential_le

set_option autoImplicit true
open FirstPassageLinearTransport
open Filter
open scoped Real Topology
noncomputable section

theorem FirstPassageLinearTransport.TimeoutRecertificationRun.deviation_add_potential_le
    {P : TimeoutHighRunData} {K₀ : ℝ}
    {L M S n elapsed q : ℕ} (hM : 1 ≤ M)
    (hrun : TimeoutRecertificationRun P K₀ L M S n elapsed q) :
    |driftGap * (elapsed : ℝ) - (((M + 1 : ℕ) : ℝ) - (q : ℝ))| +
        timeoutTimePotential P M S q ≤
      timeoutTimePotential P M S (M + 1) := by sorry

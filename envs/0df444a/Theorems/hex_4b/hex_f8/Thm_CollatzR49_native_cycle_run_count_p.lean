-- Prove2me | Theorems.hex_4b.hex_f8.Thm_CollatzR49_native_cycle_run_count_p
-- name    : CollatzR49.native_cycle_run_count_p
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-01T01:07:02.960969+00:00
-- url     : https://prove2.me/theorems/4bf84d20-3d43-5593-9431-5fab45883065
-- title:
--   Native Collatz cycles: Run-pair bound in terms of the odd clock
-- statement:
--   In the normalized frozen-gap Collatz section, a native cycle is a nonempty closed path of the two allowed guarded affine steps. Write $K$ and $p$ for the binary and odd clocks and $r$ for the number of cyclic transitions from the first step type to the second. Put $u=7\log_2(3)/11$, $v=16/(10\log_2(3))$, and $\kappa=\log(u)\log(v)/(\log(u)+\log(v))$.
--
--   The cycle satisfies $$\frac{K}{449\exp(\kappa r)}<101+75\log_2(p)+\log_2(35r/695).$$
-- source:
--   Collatz frontier, signed native run-count interface §0 (native_cycle_run_count_p), https://github.com/xiangyazi24/collatz-frontier/blob/0a0ac1feaf89bb717db17d3e94d105dd0690552f/research/dot/collatz-strict-core/r49/STATEMENTS.md

import Definitions.hex_1d.hex_59.Def_CollatzR49NativeEnvelopeCompilerProbe

open CollatzR49PhaseOneCompilerProbeR2.FrozenGap CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount

theorem CollatzR49.native_cycle_run_count_p {w : List Gap} (h : NativeCycle w) :
    (binaryClock w : ℝ) /
      (449 * Real.exp (kappa * (runPairCount w : ℝ))) <
    101 + 75 * log2 (oddClock w : ℝ) +
      log2 (35 * (runPairCount w : ℝ) / 695) := by sorry

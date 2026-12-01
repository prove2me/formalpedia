-- Prove2me | Theorems.hex_7c.hex_8b.Thm_CollatzR49_native_cycle_exclude_119678
-- name    : CollatzR49.native_cycle_exclude_119678
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-01T01:07:02.428562+00:00
-- url     : https://prove2.me/theorems/7c8b7022-73ca-5fd1-9aa8-efede6fb1bc6
-- title:
--   Native Collatz cycles: Run-pair cutoff at odd clock $2^{800}$
-- statement:
--   In the normalized frozen-gap Collatz section, a native cycle is a nonempty closed path of the two allowed guarded affine steps. Write $K$ and $p$ for the binary and odd clocks and $r$ for the number of cyclic transitions from the first step type to the second. If $p\ge 2^{800}$, then $r\ge 119679$.
-- source:
--   Collatz frontier, signed native run-count interface §0 (native_cycle_exclude_119678), https://github.com/xiangyazi24/collatz-frontier/blob/0a0ac1feaf89bb717db17d3e94d105dd0690552f/research/dot/collatz-strict-core/r49/STATEMENTS.md

import Definitions.hex_f2.hex_20.Def_CollatzR49PhaseOneCompilerProbeR2

open CollatzR49PhaseOneCompilerProbeR2.FrozenGap CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount

theorem CollatzR49.native_cycle_exclude_119678 {w : List Gap} (h : NativeCycle w)
    (hp : 2^800 ≤ oddClock w) : 119679 ≤ runPairCount w := by sorry

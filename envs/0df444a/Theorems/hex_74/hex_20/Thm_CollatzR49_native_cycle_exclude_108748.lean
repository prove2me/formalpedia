-- Prove2me | Theorems.hex_74.hex_20.Thm_CollatzR49_native_cycle_exclude_108748
-- name    : CollatzR49.native_cycle_exclude_108748
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-01T01:07:02.396154+00:00
-- url     : https://prove2.me/theorems/7420180f-3ece-53a0-9eb0-76c203187ea4
-- title:
--   Native Collatz cycles: Run-pair cutoff at odd clock $2^{729}$
-- statement:
--   In the normalized frozen-gap Collatz section, a native cycle is a nonempty closed path of the two allowed guarded affine steps. Write $K$ and $p$ for the binary and odd clocks and $r$ for the number of cyclic transitions from the first step type to the second. If $p\ge 2^{729}$, then $r\ge 108749$.
-- source:
--   Collatz frontier, signed native run-count interface §0 (native_cycle_exclude_108748), https://github.com/xiangyazi24/collatz-frontier/blob/0a0ac1feaf89bb717db17d3e94d105dd0690552f/research/dot/collatz-strict-core/r49/STATEMENTS.md

import Definitions.hex_f2.hex_20.Def_CollatzR49PhaseOneCompilerProbeR2

open CollatzR49PhaseOneCompilerProbeR2.FrozenGap CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount

theorem CollatzR49.native_cycle_exclude_108748 {w : List Gap} (h : NativeCycle w)
    (hp : 2^729 ≤ oddClock w) : 108749 ≤ runPairCount w := by sorry

-- Prove2me | Theorems.hex_ab.hex_71.Thm_Helfgott_mertensBlk0_book
-- name    : Helfgott.mertensBlk0_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-13T08:16:44.783986+00:00
-- url     : https://prove2.me/theorems/ab71afbe-ba9f-5b40-8136-8fca55017827
-- title:
--   Mertens block 0: segment [1, 262144)
-- statement:
--   Segment 0 of the (M) Mertens chain: on the interval [1, 262144) the Mertens function stays below the threshold 10^6*M(n)^2 <= 326041*n for n >= 33, and the partial sum moves from 0 to 24. Blocks of four tabulated segments keep each machine check inside one verification process.
-- source:
--   Helfgott, The ternary Goldbach conjecture, arXiv:1501.05438, Appendix A (Mertens tables)

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c

theorem Helfgott.mertensBlk0_book :
    MoebiusCert.SegGood 1 262143 0 24 := by sorry

-- Prove2me | Theorems.hex_ba.hex_dd.Thm_Helfgott_mertensBlk1_book
-- name    : Helfgott.mertensBlk1_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-13T08:16:44.940594+00:00
-- url     : https://prove2.me/theorems/baddd082-984d-5a7c-9349-def149db4889
-- title:
--   Mertens block 1: segment [262144, 100925440)
-- statement:
--   Segment 1 of the (M) Mertens chain: on the interval [262144, 100925440) the Mertens function stays below the threshold 10^6*M(n)^2 <= 326041*n for n >= 33, and the partial sum moves from 24 to 2048. Blocks of four tabulated segments keep each machine check inside one verification process.
-- source:
--   Helfgott, The ternary Goldbach conjecture, arXiv:1501.05438, Appendix A (Mertens tables)

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c

theorem Helfgott.mertensBlk1_book :
    MoebiusCert.SegGood 262144 100663296 24 2048 := by sorry

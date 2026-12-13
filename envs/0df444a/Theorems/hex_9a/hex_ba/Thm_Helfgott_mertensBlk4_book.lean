-- Prove2me | Theorems.hex_9a.hex_ba.Thm_Helfgott_mertensBlk4_book
-- name    : Helfgott.mertensBlk4_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-13T08:17:25.358979+00:00
-- url     : https://prove2.me/theorems/9aba04b9-7bd1-523e-80a5-a899687f334b
-- title:
--   Mertens block 4: segment [302252032, 402915328)
-- statement:
--   Segment 4 of the (M) Mertens chain: on [302252032, 402915328) the Mertens function satisfies 10^6*M(n)^2 <= 326041*n for n >= 33, and the running partial sum goes from -2888 to -822.
-- source:
--   Helfgott, The ternary Goldbach conjecture, arXiv:1501.05438, Appendix A (Mertens tables)

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c

theorem Helfgott.mertensBlk4_book :
    MoebiusCert.SegGood 302252032 100663296 (-2888) (-822) := by sorry

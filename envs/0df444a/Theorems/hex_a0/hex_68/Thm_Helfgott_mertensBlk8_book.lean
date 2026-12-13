-- Prove2me | Theorems.hex_a0.hex_68.Thm_Helfgott_mertensBlk8_book
-- name    : Helfgott.mertensBlk8_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-13T08:17:25.949826+00:00
-- url     : https://prove2.me/theorems/a0683ba5-9a8d-5869-bef1-949731ce3ac4
-- title:
--   Mertens block 8: segment [704905216, 805568512)
-- statement:
--   Segment 8 of the (M) Mertens chain: on [704905216, 805568512) the Mertens function satisfies 10^6*M(n)^2 <= 326041*n for n >= 33, and the running partial sum goes from -7034 to 333.
-- source:
--   Helfgott, The ternary Goldbach conjecture, arXiv:1501.05438, Appendix A (Mertens tables)

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c

theorem Helfgott.mertensBlk8_book :
    MoebiusCert.SegGood 704905216 100663296 (-7034) (333) := by sorry

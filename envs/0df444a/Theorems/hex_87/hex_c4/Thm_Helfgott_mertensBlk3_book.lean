-- Prove2me | Theorems.hex_87.hex_c4.Thm_Helfgott_mertensBlk3_book
-- name    : Helfgott.mertensBlk3_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-13T08:17:25.833297+00:00
-- url     : https://prove2.me/theorems/87c4f466-63d1-5edf-9219-354f66e935b0
-- title:
--   Mertens block 3: segment [201588736, 302252032)
-- statement:
--   Segment 3 of the (M) Mertens chain: on [201588736, 302252032) the Mertens function satisfies 10^6*M(n)^2 <= 326041*n for n >= 33, and the running partial sum goes from -188 to -2888.
-- source:
--   Helfgott, The ternary Goldbach conjecture, arXiv:1501.05438, Appendix A (Mertens tables)

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c

theorem Helfgott.mertensBlk3_book :
    MoebiusCert.SegGood 201588736 100663296 (-188) (-2888) := by sorry

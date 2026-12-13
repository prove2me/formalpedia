-- Prove2me | Theorems.hex_c4.hex_51.Thm_Helfgott_mertensBlk7_book
-- name    : Helfgott.mertensBlk7_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-13T08:17:25.771359+00:00
-- url     : https://prove2.me/theorems/c451efd9-0921-5935-845b-efdd66e411df
-- title:
--   Mertens block 7: segment [604241920, 704905216)
-- statement:
--   Segment 7 of the (M) Mertens chain: on [604241920, 704905216) the Mertens function satisfies 10^6*M(n)^2 <= 326041*n for n >= 33, and the running partial sum goes from -3723 to -7034.
-- source:
--   Helfgott, The ternary Goldbach conjecture, arXiv:1501.05438, Appendix A (Mertens tables)

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c

theorem Helfgott.mertensBlk7_book :
    MoebiusCert.SegGood 604241920 100663296 (-3723) (-7034) := by sorry

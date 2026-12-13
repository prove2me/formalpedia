-- Prove2me | Theorems.hex_49.hex_fb.Thm_Helfgott_mertensBlk6_book
-- name    : Helfgott.mertensBlk6_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-13T08:17:25.836214+00:00
-- url     : https://prove2.me/theorems/49fb9e09-1ec1-5d81-a4cd-5cb925cd4806
-- title:
--   Mertens block 6: segment [503578624, 604241920)
-- statement:
--   Segment 6 of the (M) Mertens chain: on [503578624, 604241920) the Mertens function satisfies 10^6*M(n)^2 <= 326041*n for n >= 33, and the running partial sum goes from -478 to -3723.
-- source:
--   Helfgott, The ternary Goldbach conjecture, arXiv:1501.05438, Appendix A (Mertens tables)

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c

theorem Helfgott.mertensBlk6_book :
    MoebiusCert.SegGood 503578624 100663296 (-478) (-3723) := by sorry

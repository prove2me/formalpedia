-- Prove2me | Theorems.hex_b3.hex_23.Thm_Helfgott_mertensBlk10_book
-- name    : Helfgott.mertensBlk10_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-13T08:17:26.373409+00:00
-- url     : https://prove2.me/theorems/b323b401-9d75-5b89-9366-4062d9beaf4a
-- title:
--   Mertens block 10: segment [906231808, 1000013824)
-- statement:
--   Segment 10 of the (M) Mertens chain: on [906231808, 1000013824) the Mertens function satisfies 10^6*M(n)^2 <= 326041*n for n >= 33, and the running partial sum goes from 9172 to -146.
-- source:
--   Helfgott, The ternary Goldbach conjecture, arXiv:1501.05438, Appendix A (Mertens tables)

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c

theorem Helfgott.mertensBlk10_book :
    MoebiusCert.SegGood 906231808 93782016 (9172) (-146) := by sorry

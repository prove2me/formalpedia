-- Prove2me | Theorems.hex_4b.hex_63.Thm_TaoFivePrimes_rh_fast_window256_compact_block32
-- name    : TaoFivePrimes.rh_fast_window256_compact_block32
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-16T12:05:48.780792+00:00
-- url     : https://prove2.me/theorems/4b639b70-cc67-4daa-9415-2ba7b8a755cc
-- title:
--   TaoFivePrimes.rh_fast_window256_compact_block32
-- statement:
--   All24 moment-output error budgets and reference magnitude bounds pass ordinary integer kernel checking at1024<=j<1056 with256-bit arithmetic and a lossless packed reference representation. Analytic interpretation and the final RH window are separate proofs.
-- source:
--   Platt DOI10.1090/mcom/3198. Proposed reference data and surrounding attribution sometik179 c9908072-d99a-4431-aad8-a72c6352619a and Gabewhigham.

import Definitions.hex_97.hex_63.Def_TaoFivePrimes_RHFastWindow256CompactReference

theorem TaoFivePrimes.rh_fast_window256_compact_block32 : RHFastWindow256CompactReference.block 1024 32=true := by sorry

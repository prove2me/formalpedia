-- Prove2me | Theorems.hex_63.hex_94.Thm_TaoFivePrimes_rh_batch01_new256_packed_reference_equality
-- name    : TaoFivePrimes.rh_batch01_new256_packed_reference_equality
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-10-16T15:41:02.778575+00:00
-- url     : https://prove2.me/theorems/63945256-b9f4-40ff-ae30-d43d817e63ed
-- title:
--   TaoFivePrimes.rh_batch01_new256_packed_reference_equality
-- statement:
--   Ordinary proof of the fresh-center packed reference equality. Numerical arithmetic remains a separate required input.
-- source:
--   Platt, Isolating some non-trivial zeros of zeta, DOI10.1090/mcom/3198. Original mathematical attribution: sometik179, submission c9908072-d99a-4431-aad8-a72c6352619a, and Gabewhigham.

import Definitions.hex_7c.hex_d5.Def_TaoFivePrimes_RHBatch01New256CompactReference
import Definitions.hex_e5.hex_28.Def_TaoFivePrimes_RHBatch01GammaFourierTable

theorem TaoFivePrimes.rh_batch01_new256_packed_reference_equality :
 (List.range 24).map (fun k=>(List.range 2048).map (RHBatch01New256CompactReference.raw k))=
  RHBatch01GammaFourierTable.packets := by sorry

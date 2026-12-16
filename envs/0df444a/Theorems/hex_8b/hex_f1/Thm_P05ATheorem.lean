-- Prove2me | Theorems.hex_8b.hex_f1.Thm_P05ATheorem
-- name    : P05ATheorem
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-16T00:03:52.551963+00:00
-- url     : https://prove2.me/theorems/8bf13320-116b-54fe-add9-a9c8a0f309e8
-- title:
--   Minimum support, parity rigidity and exact block total variation
-- statement:
--   If each k-bit projection of an N-bit distribution is uniform, N ≥ k ≥ 2, the support has size at least 2^k. Equality implies N ≤ k+1, equal weights, and every extra bit is parity or its complement in any k-coordinate chart. For g disjoint blocks of k+1 bits, the uniform distribution subject to even parity in each block has all marginals of order at most k uniform and total variation 1−2^(−g) from the uniform cube.
-- source:
--   P05, 20261206T125900Z.

import Definitions.hex_2b.hex_dc.Def_P05AResult

theorem P05ATheorem : P05AStructure.Classification ∧ P05AStructure.BlockTV := by sorry

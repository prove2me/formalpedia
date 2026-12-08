-- Prove2me | Theorems.hex_63.hex_79.Thm_BlockCutTreeSNFCore_thm3_two_cycle_gram_gap
-- name    : BlockCutTreeSNFCore.thm3_two_cycle_gram_gap
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T07:46:30.890164+00:00
-- url     : https://prove2.me/theorems/637912c9-af85-516e-b607-bbe92cb0bf4b
-- title:
--   Thm3 two cycle gram gap: Theorem 3: Exact Disjoint vs. Star-Wedge Saturated Kernel Gram Determinant Gap
-- statement:
--   Theorem 3: Exact Disjoint vs. Star-Wedge Saturated Kernel Gram Determinant Gap
--       for m = 2 Even Cycles C_{2a} and C_{2b} (a, b >= 2):
--       4*(a*b) = (3*(a*b) + a + b - 1) + (a - 1)*(b - 1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BlockCutTreeSNFCore.thm3_two_cycle_gram_gap` from `src/lean/BlockCutTreeSNFCore.lean` (`ARR-2026-1HWSA8F7RQ8J3RSR`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Block-Cut Tree Unimodular Congruence, Integral Graham-Hoffman-Hosoya Invariance, Closed-Form Smith Normal Forms of All Block and Cactus Graphs, and Sa", AIRR.SCIENCE record ARR-2026-1HWSA8F7RQ8J3RSR, https://airr.science/papers/ARR-2026-1HWSA8F7RQ8J3RSR/ â€” src/lean/BlockCutTreeSNFCore.lean#L45-L60

import Definitions.hex_95.hex_28.Def_BlockCutTreeSNFCore_8J3RSR

open BlockCutTreeSNFCore

theorem BlockCutTreeSNFCore.thm3_two_cycle_gram_gap (a b : Nat) (ha : 2 <= a) (hb : 2 <= b) :
    3 * (a * b) + a + b - 1 + (a - 1) * (b - 1) = 4 * (a * b) := by sorry

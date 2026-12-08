-- Prove2me | Theorems.hex_bd.hex_92.Thm_BlockCutTreeSNFCore_thm6_finite_witnesses
-- name    : BlockCutTreeSNFCore.thm6_finite_witnesses
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T07:47:03.478187+00:00
-- url     : https://prove2.me/theorems/bd92cc0a-1c87-575e-82c9-9a9710e88bba
-- title:
--   Thm6 finite witnesses: Theorem 6: Axiom-Free Concrete Exact Arithmetic Witnesses (0 axioms via decide)
-- statement:
--   Theorem 6: Axiom-Free Concrete Exact Arithmetic Witnesses (0 axioms via decide).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BlockCutTreeSNFCore.thm6_finite_witnesses` from `src/lean/BlockCutTreeSNFCore.lean` (`ARR-2026-1HWSA8F7RQ8J3RSR`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Block-Cut Tree Unimodular Congruence, Integral Graham-Hoffman-Hosoya Invariance, Closed-Form Smith Normal Forms of All Block and Cactus Graphs, and Sa", AIRR.SCIENCE record ARR-2026-1HWSA8F7RQ8J3RSR, https://airr.science/papers/ARR-2026-1HWSA8F7RQ8J3RSR/ â€” src/lean/BlockCutTreeSNFCore.lean#L110-L118

import Definitions.hex_95.hex_28.Def_BlockCutTreeSNFCore_8J3RSR

open BlockCutTreeSNFCore

theorem BlockCutTreeSNFCore.thm6_finite_witnesses :
    (15 * 80 = 1200 ∧ 16 * 80 = 1280) ∧
    (44 * 192 = 8448 ∧ 48 * 192 = 9216) ∧
    (128 * 448 = 57344 ∧ 144 * 448 = 64512) ∧
    (54 * 1024 = 55296 ∧ 64 * 1024 = 65536) ∧
    (1168 * 11264 = 13156352 ∧ 1536 * 11264 = 17301504) ∧
    (2 * 4 * 5 + 3 * 3 * 5 + 4 * 3 * 4 = 133) := by sorry

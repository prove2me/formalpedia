-- Prove2me | Theorems.hex_88.hex_57.Thm_UnionShapley_theorem_4
-- name    : UnionShapley.theorem_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:46:40.979718+00:00
-- url     : https://prove2.me/theorems/8857857c-9e32-59c8-b1de-9cade55164a0
-- title:
--   Theorem 4 — sequential extensions iff group Balanced Contributions
-- statement:
--   A group value is a sequential extension of some player value if and only if it satisfies the group Balanced Contributions identity for every pair of coalitions, with the empty group evaluated as zero.
--
--   Differences from the source:
--   - encoding: games (N, v) on arbitrary finite player sets N with v : 2^N → ℝ; values are functions of such games → players are natural numbers, N : Finset ℕ, and v : Finset ℕ → ℝ is read on subsets of N; PlayerValue/GroupValue bundle locality (they depend on v only through restrictGame N v); reason: one fixed infinite player universe in which every finite player set occurs, as the paper's Null Player Out and its infinite weight families presuppose; locality makes a Lean value exactly a function of the game (N, v)
-- source:
--   Kępczyński and Skibski, arXiv:2505.21122v4, Theorem 4, p. 9 (PDF 9)

import Definitions.hex_a6.hex_b0.Def_UnionShapley_Core

namespace UnionShapley

/-- Kępczyński–Skibski, Theorem 4. -/
theorem theorem_4 (φ : GroupValue) :
    (∃ ψ : PlayerValue, IsSequentialExtension φ ψ) ↔ GroupBalancedContributions φ := by sorry

end UnionShapley

-- Prove2me | Theorems.hex_d2.hex_f7.Thm_UnionShapley_proposition_1
-- name    : UnionShapley.proposition_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:46:29.462493+00:00
-- url     : https://prove2.me/theorems/d2f77d1e-0c32-5ac3-a400-6e4f8e869694
-- title:
--   Proposition 1 — unique sequential extension iff Balanced Contributions
-- statement:
--   A player value admits a sequential extension if and only if it satisfies Balanced Contributions, and whenever the extension exists it is unique on every game and nonempty coalition.
--
--   Differences from the source:
--   - encoding: games (N, v) on arbitrary finite player sets N with v : 2^N → ℝ; values are functions of such games → players are natural numbers, N : Finset ℕ, and v : Finset ℕ → ℝ is read on subsets of N; PlayerValue/GroupValue bundle locality (they depend on v only through restrictGame N v); reason: one fixed infinite player universe in which every finite player set occurs, as the paper's Null Player Out and its infinite weight families presuppose; locality makes a Lean value exactly a function of the game (N, v)
-- source:
--   Kępczyński and Skibski, arXiv:2505.21122v4, Proposition 1, p. 6 (PDF 6)

import Definitions.hex_a6.hex_b0.Def_UnionShapley_Core

namespace UnionShapley

/-- Kępczyński–Skibski, Proposition 1, including uniqueness. -/
theorem proposition_1 (ψ : PlayerValue) :
    PlayerBalancedContributions ψ ↔
      ExistsUniqueValue (fun φ => IsSequentialExtension φ ψ) := by sorry

end UnionShapley

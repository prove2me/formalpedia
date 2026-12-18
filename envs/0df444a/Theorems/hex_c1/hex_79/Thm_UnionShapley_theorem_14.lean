-- Prove2me | Theorems.hex_c1.hex_79.Thm_UnionShapley_theorem_14
-- name    : UnionShapley.theorem_14
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:47:39.566931+00:00
-- url     : https://prove2.me/theorems/c179a809-4b69-5d31-8e5d-0225d31aa84e
-- title:
--   Theorem 14 — seven-axiom characterization of Union Shapley
-- statement:
--   Union Shapley is the unique value satisfying Linearity, Symmetry, Dummy Player, Weak Monotonicity, Null Player Out, Singleton-Efficiency, and Group Equality.
--
--   Differences from the source:
--   - encoding: games (N, v) on arbitrary finite player sets N with v : 2^N → ℝ; values are functions of such games → players are natural numbers, N : Finset ℕ, and v : Finset ℕ → ℝ is read on subsets of N; PlayerValue/GroupValue bundle locality (they depend on v only through restrictGame N v); reason: one fixed infinite player universe in which every finite player set occurs, as the paper's Null Player Out and its infinite weight families presuppose; locality makes a Lean value exactly a function of the game (N, v)
-- source:
--   Kępczyński and Skibski, arXiv:2505.21122v4, Theorem 14, p. 14 (PDF 14)

import Definitions.hex_a6.hex_b0.Def_UnionShapley_Core

namespace UnionShapley

/-- Kępczyński–Skibski, Theorem 14. -/
theorem theorem_14 :
    UniqueValue unionShapley (fun φ =>
      GroupLinearity φ ∧ GroupSymmetry φ ∧ GroupDummyPlayer φ ∧
      WeakMonotonicity φ ∧ GroupNullOut φ ∧ SingletonEfficiency φ ∧ GroupEquality φ) := by sorry

end UnionShapley

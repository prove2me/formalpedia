-- Prove2me | Theorems.hex_a9.hex_11.Thm_UnionShapley_theorem_15
-- name    : UnionShapley.theorem_15
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:47:38.088928+00:00
-- url     : https://prove2.me/theorems/a911c708-e663-5fc3-acb9-6a2fa2c9c386
-- title:
--   Theorem 15 — seven-axiom characterization of the sum Shapley extension
-- statement:
--   The sum extension of Shapley is the unique value satisfying Linearity, Symmetry, Dummy Player, Weak Monotonicity, Null Player Out, Singleton-Efficiency, and Group Proportionality.
--
--   Differences from the source:
--   - encoding: games (N, v) on arbitrary finite player sets N with v : 2^N → ℝ; values are functions of such games → players are natural numbers, N : Finset ℕ, and v : Finset ℕ → ℝ is read on subsets of N; PlayerValue/GroupValue bundle locality (they depend on v only through restrictGame N v); reason: one fixed infinite player universe in which every finite player set occurs, as the paper's Null Player Out and its infinite weight families presuppose; locality makes a Lean value exactly a function of the game (N, v)
-- source:
--   Kępczyński and Skibski, arXiv:2505.21122v4, Theorem 15, p. 14 (PDF 14)

import Definitions.hex_a6.hex_b0.Def_UnionShapley_Core

namespace UnionShapley

/-- Kępczyński–Skibski, Theorem 15. -/
theorem theorem_15 :
    UniqueValue sumShapley (fun φ =>
      GroupLinearity φ ∧ GroupSymmetry φ ∧ GroupDummyPlayer φ ∧
      WeakMonotonicity φ ∧ GroupNullOut φ ∧ SingletonEfficiency φ ∧
      GroupProportionality φ) := by sorry

end UnionShapley

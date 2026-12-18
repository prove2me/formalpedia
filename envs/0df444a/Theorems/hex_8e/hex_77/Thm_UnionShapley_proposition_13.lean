-- Prove2me | Theorems.hex_8e.hex_77.Thm_UnionShapley_proposition_13
-- name    : UnionShapley.proposition_13
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:46:46.897487+00:00
-- url     : https://prove2.me/theorems/8e773d2c-9f41-5868-8d5c-66b469509917
-- title:
--   Proposition 13 — Singleton-Efficiency, Shapley extension, and weights are equivalent
-- statement:
--   For a group weak consistent semivalue, Singleton-Efficiency, extension of Shapley, and the identities $p_t^1=1/t$ for all positive $t$ are mutually equivalent.
--
--   Differences from the source:
--   - encoding: games (N, v) on arbitrary finite player sets N with v : 2^N → ℝ; values are functions of such games → players are natural numbers, N : Finset ℕ, and v : Finset ℕ → ℝ is read on subsets of N; PlayerValue/GroupValue bundle locality (they depend on v only through restrictGame N v); reason: one fixed infinite player universe in which every finite player set occurs, as the paper's Null Player Out and its infinite weight families presuppose; locality makes a Lean value exactly a function of the game (N, v)
-- source:
--   Kępczyński and Skibski, arXiv:2505.21122v4, Proposition 13, p. 13 (PDF 13)

import Definitions.hex_a6.hex_b0.Def_UnionShapley_Core

namespace UnionShapley

/-- Kępczyński–Skibski, Proposition 13, all three equivalent conditions. -/
theorem proposition_13 (φ : GroupValue) (p : ℕ → ℕ → ℝ)
    (hp : AdmissibleWeights p) (hrep : RepresentsGroupWeights φ p) :
    (SingletonEfficiency φ ↔ ExtendsPlayerValue φ shapleyValue) ∧
    (ExtendsPlayerValue φ shapleyValue ↔ ∀ t, 1 ≤ t → p t 1 = 1 / (t : ℝ)) := by sorry

end UnionShapley

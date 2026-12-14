-- Prove2me | Theorems.hex_55.hex_49.Thm_OAI_NumberTheory_Transcendence_Exponential_four_exponentials_logarithm
-- name    : OAI.NumberTheory.Transcendence.Exponential.four_exponentials_logarithm
-- status  : Open
-- author  : @dbenbenn
-- created : 2026-12-14T17:09:39.373172+00:00
-- url     : https://prove2.me/theorems/554992f5-7d95-5c22-a6d3-30c11f46055e
-- title:
--   Corollary 1.3 — the strong four exponentials conjecture
-- statement:
--   OpenAI, p. 3: “**Corollary 1.3** (Logarithms and four exponentials). … *If each pair is linearly independent over $\overline{\mathbb{Q}}$, some $x_i y_j$ lies outside the $\overline{\mathbb{Q}}$-span of $1$ and all logarithms of algebraic numbers.*”
--
--   The statement: for all `x y : Fin 2 → ℂ` that are linearly independent over $\overline{\mathbb{Q}}$ (`ℚ̄` is `algebraicClosure ℚ ℂ`), there are `i j : Fin 2` such that $x_i y_j$ does not lie in the $\overline{\mathbb{Q}}$-linear span of $\{1\} \cup \{z \in \mathbb{C} : e^z \in \overline{\mathbb{Q}}\}$. The set $\{z : e^z \in \overline{\mathbb{Q}}\}$ is the set of all logarithms of algebraic numbers; an exponential is never zero, so these are logarithms of nonzero algebraic numbers.
--
--   The paper calls this “the strong four exponentials conjecture, a formulation suggested by Roy's work on matrices of logarithms” (p. 2).
-- source:
--   OpenAI, Schanuel's conjecture, OpenAI Math Release preprint, December 11, 2026, https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Schanuels-conjecture-December-11-2026/paper.pdf, p. 3, Corollary 1.3; Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/ComplexFourExponentials.lean (result family 382), Apache License 2.0

import Mathlib.Analysis.Complex.Exponential
import Mathlib.FieldTheory.AlgebraicClosure

namespace OAI.NumberTheory.Transcendence.Exponential

local notation "ℚ̄" => algebraicClosure ℚ ℂ

theorem four_exponentials_logarithm (x y : Fin 2 → ℂ)
    (hx : LinearIndependent ℚ̄ x) (hy : LinearIndependent ℚ̄ y) :
    ∃ i j, x i * y j ∉ Submodule.span ℚ̄ (insert 1 {z | Complex.exp z ∈ ℚ̄}) := by
  sorry

end OAI.NumberTheory.Transcendence.Exponential

-- Prove2me | Theorems.hex_5f.hex_1d.Thm_OAI_NumberTheory_Transcendence_Exponential_four_exponentials_conjecture
-- name    : OAI.NumberTheory.Transcendence.Exponential.four_exponentials_conjecture
-- status  : Open
-- author  : @dbenbenn
-- created : 2026-12-14T17:09:30.429465+00:00
-- url     : https://prove2.me/theorems/5f1d8835-a6c2-5951-b3ea-7e6ad0b14f12
-- title:
--   Corollary 1.3 — the four exponentials conjecture
-- statement:
--   OpenAI, p. 3: “**Corollary 1.3** (Logarithms and four exponentials). … *If each of the pairs $x_1, x_2$ and $y_1, y_2$ in $\mathbb{C}$ is linearly independent over $\mathbb{Q}$, some $e^{x_i y_j}$ is transcendental.*”
--
--   The statement: for all `x y : Fin 2 → ℂ` that are linearly independent over $\mathbb{Q}$, there are `i j : Fin 2` such that $e^{x_i y_j}$ (`Complex.exp (x i * y j)`) is transcendental over $\mathbb{Q}$. The paper introduces the conjecture on p. 2: “It also settles the four exponentials conjecture, attributed by Waldschmidt [23, Conjecture 3.7 and preceding sentence] to Schneider, Lang and Ramachandra.”
-- source:
--   OpenAI, Schanuel's conjecture, OpenAI Math Release preprint, December 11, 2026, https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Schanuels-conjecture-December-11-2026/paper.pdf, p. 3, Corollary 1.3; Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/FourExponentials.lean (result family 382), Apache License 2.0

import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Exponential
import Mathlib.RingTheory.Algebraic.Defs

open Complex

namespace OAI.NumberTheory.Transcendence.Exponential

theorem four_exponentials_conjecture (x : Fin 2 → ℂ) (y : Fin 2 → ℂ)
    (h1 : LinearIndependent ℚ x) (h2 : LinearIndependent ℚ y) :
    ∃ i j : Fin 2, Transcendental ℚ (exp (x i * y j)) := by
  sorry

end OAI.NumberTheory.Transcendence.Exponential

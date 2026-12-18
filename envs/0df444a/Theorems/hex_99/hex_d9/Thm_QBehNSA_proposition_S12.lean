-- Prove2me | Theorems.hex_99.hex_d9.Thm_QBehNSA_proposition_S12
-- name    : QBehNSA.proposition_S12
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:16:25.403804+00:00
-- url     : https://prove2.me/theorems/99d9c4fd-98ae-5175-aa87-c51c6f2d457c
-- title:
--   Proposition S12 — every semialgebraic $R\supseteq\mathcal C_q$ contains a tail interval $\{p_\alpha:\alpha\in(\beta,2)\}$
-- statement:
--   Let $R\subseteq\mathbb R^{64}$ be semialgebraic with $\mathcal C_q\subseteq R$. There is $\beta\in(1,2)$ such that $p_\alpha\in R$ for every $\alpha\in(\beta,2)$. (The Letter states the same result as Corollary 2, p. 4.)
--
--   Differences from the source:
--   - encoding: inputs $i,j\in\{1,2,3,4\}$, outputs $a,b\in\{0,1\}$, $p\in\mathbb R^{64}$ with the Euclidean topology → inputs `Fin 4` $=\{0,\dots,3\}$, outputs `Fin 2`, $p$ a function on `Fin 2 × Fin 2 × Fin 4 × Fin 4` with the product topology; reason: relabelling of the inputs; the product topology on $\mathbb R^{64}$ is the Euclidean topology
--   - encoding: finite Boolean combinations of polynomial equations and inequalities with arbitrary real coefficients → the points whose sign vector under finitely many real polynomials lies in a given set of sign vectors; reason: a Boolean combination is decided by the signs of its polynomials, and each sign vector is a conjunction of sign conditions; the same sets
-- source:
--   Gao, Ji, Liu, Quantum Behaviors Are Not Semialgebraic, arXiv:2609.18865v1, Proposition S12, p. 11 (Corollary 2, p. 4)

import Mathlib
import Definitions.hex_38.hex_ef.Def_QBehNSA_Models
import Definitions.hex_28.hex_0b.Def_QBehNSA_Curve
import Definitions.hex_9d.hex_30.Def_QBehNSA_Semialgebraic

namespace QBehNSA

/-- **Proposition S12 (A tail interval is unavoidable).** arXiv:2609.18865v1, Proposition S12,
p. 11 (restated in the Letter as Corollary 2, p. 4). Let `R ⊆ ℝ⁶⁴` be semialgebraic with
`C_q ⊆ R`. There is `β ∈ (1, 2)` such that `p_α ∈ R` for every `α ∈ (β, 2)`. -/
theorem proposition_S12 (R : Set (Behavior (Fin 4) (Fin 4) 2 2)) (hR : IsSemialgebraic R)
    (hq : Cq (Fin 4) (Fin 4) 2 2 ⊆ R) :
    ∃ β : ℝ, 1 < β ∧ β < 2 ∧ ∀ α : ℝ, β < α → α < 2 → curve α ∈ R := by sorry

end QBehNSA

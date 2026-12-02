-- Prove2me | Theorems.hex_b8.hex_d9.Thm_RobustQueueRatio_SPStability_ville_alternative
-- name    : RobustQueueRatio.SPStability.ville_alternative
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T07:15:18.269754+00:00
-- url     : https://prove2.me/theorems/b8d9ea85-4fa0-51cd-9415-a03bf52f20b7
-- title:
--   Ville's theorem of the alternative: $\exists y>0,\ y^\top M<0$ or $\exists v\ge0,\ v\ne0,\ Mv\ge0$
-- statement:
--   This is Ville's theorem of the alternative (a variant of Gordan's theorem), the linear-programming duality tool behind the theory of $S$-matrices used in the mission.
--
--   Let $M$ be a real $m\times n$ matrix (rows and columns indexed by arbitrary finite sets). Then at least one of the following holds:
--
--   1. there is a strictly positive vector $y\in\mathbb R^m$, $y>0$, with
--   $$
--   y^{\top}M<0 \quad\text{(every entry strictly negative)};
--   $$
--   2. there is a nonzero nonnegative vector $v\in\mathbb R^n$, $v\ge 0$, $v\neq 0$, with
--   $$
--   Mv\ge 0 .
--   $$
--
--   Applied to $M=-R^{\top}$ for a square matrix $R$, it says: either $R$ is an $S$-matrix in the sense of Definition 4 of the source (there is $u>0$ with $Ru>0$), or there is $z\ge 0$, $z\ne 0$ with $z^{\top}R\le 0$. This is the standard certificate of the failure of the $S$-property and is the basic duality step in proving that completely-$S$ is preserved along the segments of Theorem 5.
--
--   **Formalization Note** `y ᵥ* M` is the row vector $y^{\top}M$ and `M *ᵥ v` is $Mv$. The two alternatives are in fact mutually exclusive, but only the disjunction is stated.
-- source:
--   J. Ville (1938), theorem of the alternative; see O. L. Mangasarian, Nonlinear Programming (McGraw-Hill 1969), Ch. 2 (theorems of the alternative). Used for S-matrices as in Zhao, Gurvich & Hasenbein, arXiv:2303.17746v3, Definition 4 (p. 10) and proof of Theorem 5 (pp. 13, 24-25).

import Mathlib
open Matrix

namespace RobustQueueRatio.SPStability

/-- Ville's theorem of the alternative (Gordan-type), rectangular form. -/
theorem ville_alternative {m n : Type} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    (∃ y : m → ℝ, (∀ i, 0 < y i) ∧ ∀ j, (y ᵥ* M) j < 0) ∨
      (∃ v : n → ℝ, (∀ j, 0 ≤ v j) ∧ v ≠ 0 ∧ ∀ i, 0 ≤ (M *ᵥ v) i) := by sorry

end RobustQueueRatio.SPStability

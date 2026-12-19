-- Prove2me | Theorems.hex_c1.hex_d8.Thm_ConstructiveBundling_lemma_5
-- name    : ConstructiveBundling.lemma_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T17:29:46.256507+00:00
-- url     : https://prove2.me/theorems/c1d8567a-8b16-5a57-b6d1-01c69e18db08
-- title:
--   Lemma 5 — no stochastic matrix with non-unit diagonal satisfies $x \le \Lambda x$ for distinct $x$
-- statement:
--   For any $n \ge 1$ and pairwise distinct $x_1, \dots, x_n \in \mathbb R$ there is no $\Lambda = (\lambda_{ij})_{n \times n}$ with (1) $\lambda_{ij} \in [0,1]$, $\lambda_{ii} \ne 1$, $\sum_j \lambda_{ij} = 1$ for all $i, j$, and (2) $x \le \Lambda x$ componentwise.
--
--   Differences from the source:
--   - reading: n ∈ ℕ → n ≥ 1; reason: ℕ = {1, 2, …} here: at n = 0 the empty matrix satisfies conditions 1–2 vacuously and the claim fails
--   - encoding: distinctive x_1, …, x_n → x : Fin n → ℝ injective; reason: pairwise distinct
-- source:
--   Feng, A Constructive Characterization of Optimal Bundling, arXiv:2502.07863v4, Lemma 5, OA p. 4, PDF p. 50

import Mathlib
import Definitions.hex_e0.hex_70.Def_ConstructiveBundling_Model

namespace ConstructiveBundling

/-- **Lemma 5** (arXiv:2502.07863v4, Lemma 5, OA p. 4). For any `n ≥ 1` and pairwise distinct
`x₁, …, x_n ∈ ℝ`, there does not exist `Λ = (λ_ij)_{n×n}` such that (1) `λ_ij ∈ [0, 1]`, `λ_ii ≠ 1` and
`∑_j λ_ij = 1` for all `i, j`, and (2) `(x₁, …, x_n)′ ≤ Λ(x₁, …, x_n)′` componentwise. -/
theorem lemma_5 (n : ℕ) (hn : 1 ≤ n) (x : Fin n → ℝ) (hx : Function.Injective x) :
    ¬ ∃ Λ : Matrix (Fin n) (Fin n) ℝ, (∀ i j, Λ i j ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ i, Λ i i ≠ 1) ∧
      (∀ i, ∑ j, Λ i j = 1) ∧ ∀ i, x i ≤ ∑ j, Λ i j * x j := by sorry

end ConstructiveBundling

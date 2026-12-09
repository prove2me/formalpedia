-- Prove2me | Theorems.hex_8e.hex_ff.Thm_AHU_Arith_lemma_8_5
-- name    : AHU.Arith.lemma_8_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T12:55:13.963762+00:00
-- url     : https://prove2.me/theorems/8eff698c-48e5-5d5a-a4ca-e724411c4af9
-- title:
--   Lemma 8.5 — R_ij maps (a_i, a_{i+1}) to (a_j, a_{j+1}); R_0j = [x_j y_j; x_{j+1} y_{j+1}]
-- statement:
--   For the remainder sequence $a_0,\dots,a_k$ of $(a_0,a_1)$ and the $x_i,y_i$ of the extended Euclidean algorithm: (a) $[a_j;a_{j+1}]=R_{ij}[a_i;a_{i+1}]$ for $i<j<k$; (b) $R_{0j}=\begin{bmatrix}x_j&y_j\\x_{j+1}&y_{j+1}\end{bmatrix}$ for $0\le j<k$.
--
--   Differences from the source:
--   - generalization: integers (§8.8) → an arbitrary Euclidean domain; reason: integers and polynomials over a field (used in §8.9, p. 303) are instances
--   - encoding: j < k (k the index of the last nonzero remainder) → a_{j+1} ≠ 0 (remSeq a₀ a₁ (j + 1) ≠ 0); reason: the nonzero terms of the remainder sequence are exactly a_0, …, a_k, so a_{j+1} ≠ 0 iff j + 1 ≤ k
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), Lemma 8.5, p. 302

import Mathlib
import Definitions.hex_fe.hex_88.Def_AHU_Arith_remSeq
import Definitions.hex_96.hex_40.Def_AHU_Arith_bezX
import Definitions.hex_b2.hex_4c.Def_AHU_Arith_Rmat

open Matrix

namespace AHU.Arith

/-- Lemma 8.5 (p. 302), Aho, Hopcroft & Ullman (1974): for the remainder sequence
`a₀, a₁, …, a_k` of `(a₀, a₁)` and the `x_i, y_i` of Algorithm 8.6,
a) `[a_j; a_{j+1}] = R_ij [a_i; a_{i+1}]` for `i < j < k`, and
b) `R_0j = [x_j y_j; x_{j+1} y_{j+1}]` for `0 ≤ j < k`.
Here `j < k` is `a_{j+1} ≠ 0`.  Stated over an arbitrary Euclidean domain (integers in §8.8,
polynomials over a field in §8.9). -/
theorem lemma_8_5 {R : Type*} [EuclideanDomain R] (a₀ a₁ : R) :
    (∀ i j : ℕ, i < j → remSeq a₀ a₁ (j + 1) ≠ 0 →
      Rmat a₀ a₁ i j *ᵥ ![remSeq a₀ a₁ i, remSeq a₀ a₁ (i + 1)] =
        ![remSeq a₀ a₁ j, remSeq a₀ a₁ (j + 1)]) ∧
    (∀ j : ℕ, remSeq a₀ a₁ (j + 1) ≠ 0 →
      Rmat a₀ a₁ 0 j = !![bezX a₀ a₁ j, bezY a₀ a₁ j; bezX a₀ a₁ (j + 1), bezY a₀ a₁ (j + 1)]) := by sorry

end AHU.Arith

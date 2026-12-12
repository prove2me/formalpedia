-- Prove2me | Theorems.hex_80.hex_14.Thm_FasterRandDD_lemma_S1
-- name    : FasterRandDD.lemma_S1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:17:27.279381+00:00
-- url     : https://prove2.me/theorems/80149f03-3da3-5ac8-b539-bbd129a03931
-- title:
--   Lemma S1 (corrected: Σ_{i=0}^{m−1} y_i = 0) — digit-product weights annihilate polynomials of degree < k₂
-- statement:
--   Let $m\ge2$ and let $y_0,\dots,y_{m-1}$ be reals with $\sum_{i=0}^{m-1}y_i=0$ and $y_0=1$. For $n\in\mathbb N$ with base-$m$ digits $n=n_0+mn_1+m^2n_2+\cdots$ let $x_n=\prod_ky_{n_k}$ (leading zero digits contribute $y_0=1$). Then for every real polynomial $p$ of degree at most $k_1$ and every $k_2>k_1$,
--   $$\sum_{n=0}^{m^{k_2}-1}x_n\,p(n)=0 .$$
--
--   Differences from the source:
--   - correction: Σ_{i=1}^{m} y_i = 0 → Σ_{i=0}^{m−1} y_i = 0; reason: index typo: the array is (y_0, …, y_{m−1}) and y_m does not exist; the proof's step (S75) needs Σ_{k=0}^{m−1} y_k p(mn'+k) to drop a degree, which is the condition Σ_{i<m} y_i = 0; no case is excluded
--   - reading: a polynomial p(n) 'with order k₁' → a real polynomial of degree ≤ k₁; reason: the statement for every degree d ≤ k₁ < k₂ is the same family of claims
--   - encoding: an array (y_0, …, y_{m−1}) and the digit-m representation → y : ℕ → ℝ with x_n = ∏ over Nat.digits m n of y; m ≥ 2; reason: digits are < m, so only y_0, …, y_{m−1} are used; leading zeros contribute y_0 = 1; a digit-m representation needs m ≥ 2
-- source:
--   C. Yi, L. Kim, M. Marvian, Faster Randomized Dynamical Decoupling, arXiv:2409.18369v2, Lemma S1, SM p. 9 (PDF p. 16)

import Mathlib

/-!
Lemma S1 — Yi, Kim, Marvian, *Faster Randomized Dynamical Decoupling*, arXiv:2409.18369v2,
SM p. 9, Eq. (S74) (PDF p. 16).

`m ≥ 2`; reals `y₀, …, y_{m-1}` (the values `y i` for `i < m`; no other value is ever used,
since base-`m` digits are `< m`) with `Σ_{i=0}^{m-1} y_i = 0` and `y₀ = 1`;
`x_n = Π_k y_{n_k}` over the base-`m` digits `n = n₀ + m n₁ + m² n₂ + ⋯` (leading zero digits
contribute `y₀ = 1`); `p` a real polynomial of degree at most `k₁`. Then
`Σ_{n=0}^{m^{k₂}-1} x_n p(n) = 0` for every `k₂ > k₁`.
-/

namespace FasterRandDD

theorem lemma_S1 (m : ℕ) (hm : 2 ≤ m) (y : ℕ → ℝ)
    (hsum : ∑ i ∈ Finset.range m, y i = 0) (hy0 : y 0 = 1)
    (p : Polynomial ℝ) (k₁ k₂ : ℕ) (hp : p.natDegree ≤ k₁) (hk : k₁ < k₂) :
    ∑ n ∈ Finset.range (m ^ k₂), ((Nat.digits m n).map y).prod * p.eval (n : ℝ) = 0 := by sorry

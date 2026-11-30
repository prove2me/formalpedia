-- Prove2me | Theorems.hex_6a.hex_d1.Thm_IDPDilation_nfold_idp_block
-- name    : IDPDilation.nfold_idp_block
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:09:12.016899+00:00
-- url     : https://prove2.me/theorems/6ad1f1eb-0497-5758-9976-65f1d7ab72e8
-- title:
--   $n$-fold systems have the IDP after a bounded dilation (Ligthart, Lemma 9)
-- statement:
--   Let $r,N,U$ be integers with $N\ge 1$, and let $\sigma$ be a finite index set of local constraints. Consider $n$ blocks. Block $i$ has a matrix $B_i\in\mathbb Z^{r\times t_i}$ (global constraints) and a matrix $D_i\in\mathbb Z^{\sigma\times t_i}$ (local constraints). Assume:
--
--   1. Each $D_i$ has the integer decomposition property after an $N$-dilation. That is, whenever $k\ge1$, $x\in\mathbb Z^{t_i}_{\ge0}$ and $D_ix=kN\,b$, the vector $x$ is a sum of $k$ nonnegative integer vectors $x^l$ with $D_ix^l=N\,b$.
--   2. Each matrix $\begin{pmatrix}B_i & I\\ D_i & 0\end{pmatrix}$ has $\ell_\infty$-Graver complexity at most $U$. That is, every integral kernel element is a sum of conformal integral kernel elements of sup-norm at most $U$.
--
--   Put $K=(2(4r+1)U+1)^r$ and
--
--   $$M=K\cdot\mathrm{lcm}(1,\dots,K)\cdot N.$$
--
--   Then the $n$-fold system has the IDP after an $M$-dilation. Precisely, let $k\ge1$, and let $x_1,\dots,x_n\ge0$ be integral and satisfy
--
--   $$\sum_i B_ix_i=kM\,b_0,\qquad D_ix_i=kM\,b_i\ (i=1,\dots,n).$$
--
--   Then there are nonnegative integral $x^l_i$ for $l=1,\dots,k$ such that $\sum_iB_ix^l_i=M\,b_0$ and $D_ix^l_i=M\,b_i$ for every $l$, and $\sum_lx^l_i=x_i$ for every $i$.
--
--   The point is that $M$ depends only on $r$, $U$ and $N$, not on the number $n$ of blocks. Combined with the Graver bound, this yields a dilation factor $2^{(O(r+s)\Delta)^{r(r+s)}}$ under which $n$-fold matrices have the IDP. The IDP in turn implies periodic convexity of their value functions.
--
--   **Formalization Note** The two hypotheses are stated explicitly, the IDP by its defining decomposition and the Graver bound by conformal decomposition. The block matrix is Mathlib's `Matrix.fromBlocks`, and $\mathrm{lcm}(1,\dots,K)$ is `(Finset.Icc 1 K).lcm id`.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, p. 9-10, Lemma 9 (block form), with the explicit dilation factor M = K·lcm(1..K)·N, K = (2(4r+1)U+1)^r, coming from the colorful Steinitz Lemma 10 (constant 4r+1 for the sup norm) and Lemma 8 for d = 1.

import Mathlib

open Matrix

namespace IDPDilation

theorem nfold_idp_block (r : ℕ) (σ : Type) [Fintype σ] (N U : ℕ) (hN : 0 < N)
    (n : ℕ) (t : Fin n → ℕ) (B : (i : Fin n) → Matrix (Fin r) (Fin (t i)) ℤ)
    (D : (i : Fin n) → Matrix σ (Fin (t i)) ℤ)
    (hD : ∀ i (k : ℕ), 0 < k → ∀ (b : σ → ℤ) (x : Fin (t i) → ℤ), 0 ≤ x →
      D i *ᵥ x = ((k * N : ℕ) : ℤ) • b →
      ∃ xs : Fin k → Fin (t i) → ℤ, (∀ l, 0 ≤ xs l ∧ D i *ᵥ xs l = (N : ℤ) • b) ∧ ∑ l, xs l = x)
    (hG : ∀ i (y : Fin (t i) ⊕ Fin r → ℤ),
      Matrix.fromBlocks (B i) (1 : Matrix (Fin r) (Fin r) ℤ) (D i) (0 : Matrix σ (Fin r) ℤ) *ᵥ y = 0 →
      ∃ gs : List (Fin (t i) ⊕ Fin r → ℤ),
        (∀ g ∈ gs, Matrix.fromBlocks (B i) (1 : Matrix (Fin r) (Fin r) ℤ) (D i)
            (0 : Matrix σ (Fin r) ℤ) *ᵥ g = 0 ∧
          (∀ j, 0 ≤ g j * y j ∧ |g j| ≤ |y j|) ∧ ∀ j, |g j| ≤ (U : ℤ)) ∧ gs.sum = y)
    (k : ℕ) (hk : 0 < k) (b0 : Fin r → ℤ) (b : Fin n → σ → ℤ) (x : (i : Fin n) → Fin (t i) → ℤ)
    (hx : ∀ i, 0 ≤ x i)
    (h0 : ∑ i, B i *ᵥ x i = ((k * (((2 * (4 * r + 1) * U + 1) ^ r) *
      (Finset.Icc 1 ((2 * (4 * r + 1) * U + 1) ^ r)).lcm id * N) : ℕ) : ℤ) • b0)
    (h1 : ∀ i, D i *ᵥ x i = ((k * (((2 * (4 * r + 1) * U + 1) ^ r) *
      (Finset.Icc 1 ((2 * (4 * r + 1) * U + 1) ^ r)).lcm id * N) : ℕ) : ℤ) • b i) :
    ∃ xs : Fin k → (i : Fin n) → Fin (t i) → ℤ,
      (∀ l i, 0 ≤ xs l i) ∧
      (∀ l, ∑ i, B i *ᵥ xs l i = (((((2 * (4 * r + 1) * U + 1) ^ r) *
        (Finset.Icc 1 ((2 * (4 * r + 1) * U + 1) ^ r)).lcm id * N) : ℕ) : ℤ) • b0) ∧
      (∀ l i, D i *ᵥ xs l i = (((((2 * (4 * r + 1) * U + 1) ^ r) *
        (Finset.Icc 1 ((2 * (4 * r + 1) * U + 1) ^ r)).lcm id * N) : ℕ) : ℤ) • b i) ∧
      ∀ i, ∑ l, xs l i = x i := by sorry

end IDPDilation

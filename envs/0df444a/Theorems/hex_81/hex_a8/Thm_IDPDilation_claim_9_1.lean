-- Prove2me | Theorems.hex_81.hex_a8.Thm_IDPDilation_claim_9_1
-- name    : IDPDilation.claim_9_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:34:09.3155+00:00
-- url     : https://prove2.me/theorems/81a84a00-be78-55ef-956b-cbfd7453209f
-- title:
--   Extracting a proper sub-solution from a large-multiplicity $n$-fold solution (Ligthart, Claim 9.1)
-- statement:
--   Let $r,N,U\in\mathbb Z_{\ge0}$, and consider an $n$-fold matrix with linking blocks $B_i\in\mathbb Z^{r\times t_i}$ and local blocks $D_i\in\mathbb Z^{s\times t_i}$, $i\in[n]$. Assume:
--
--   1. each $D_i$ has the integer decomposition property after an $N$-dilation: whenever $y\ge0$ is integral and $D_iy=kNb$ with $k\ge1$, $y$ is a sum of $k$ nonnegative integral solutions of $D_iy^l=Nb$;
--   2. each composite matrix $\begin{bmatrix}B_i&I\\D_i&0\end{bmatrix}$ has $\ell_\infty$-Graver complexity at most $U$, i.e. every integer kernel vector is a conformal sum of kernel vectors with entries bounded by $U$.
--
--   Put $\bar k=(2(4r+1)U+1)^r$. Let $q>\bar k$, and let $x=(x_1,\dots,x_n)\ge0$ be integral with
--
--   $$\sum_iB_ix_i=qN\,b_0,\qquad D_ix_i=qN\,b_i\quad(i\in[n]).$$
--
--   Then there are an integer $0<q'<q$ and an integral vector $\hat x$ with $0\le\hat x\le x$ such that
--
--   $$\sum_iB_i\hat x_i=q'N\,b_0,\qquad D_i\hat x_i=q'N\,b_i\quad(i\in[n]).$$
--
--   Repeatedly peeling off such sub-solutions decomposes any solution of a high-multiplicity system into pieces of multiplicity at most $\bar k$. Lemma 9 then merges the pieces into $k$ groups of equal multiplicity, proving that $n$-fold matrices have the IDP after an $\bar k\cdot\operatorname{lcm}\{1,\dots,\bar k\}\cdot N$-dilation.
--
--   **Formalization Note** The source's threshold is $\bar k=(2(4r-2)U+1)^r$; here the colorful Steinitz constant $4r+1$ is used instead of $4r-2$, giving the same $O(rU)^r$ bound. Both hypotheses are stated directly as decomposition properties of the given matrices.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, Section 2.2, pp. 10–11, Claim 9.1 in the proof of Lemma 9 (k̄ = (2(4r−2)U+1)^r = O(rU)^r; uses Lemma 10 (colorful Steinitz) and Lemma 11 (balancing)). Cited as [Lig26] in the mission source, where Lemma 9 underlies Lemma 5 (Corollary 12 of Lig26).

import Mathlib

open Matrix

namespace IDPDilation

theorem claim_9_1 (r : ℕ) (σ : Type) [Fintype σ] (N U : ℕ)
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
    (q : ℕ) (hq : (2 * (4 * r + 1) * U + 1) ^ r < q) (b0 : Fin r → ℤ) (b : Fin n → σ → ℤ)
    (x : (i : Fin n) → Fin (t i) → ℤ) (hx : ∀ i, 0 ≤ x i)
    (h0 : ∑ i, B i *ᵥ x i = ((q * N : ℕ) : ℤ) • b0)
    (h1 : ∀ i, D i *ᵥ x i = ((q * N : ℕ) : ℤ) • b i) :
    ∃ q', 0 < q' ∧ q' < q ∧ ∃ xh : (i : Fin n) → Fin (t i) → ℤ,
      (∀ i, 0 ≤ xh i ∧ xh i ≤ x i) ∧ ∑ i, B i *ᵥ xh i = ((q' * N : ℕ) : ℤ) • b0 ∧
        ∀ i, D i *ᵥ xh i = ((q' * N : ℕ) : ℤ) • b i := by sorry

end IDPDilation

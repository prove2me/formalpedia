-- Prove2me | Theorems.hex_c4.hex_2d.Thm_IDPDilation_lemma_14
-- name    : IDPDilation.lemma_14
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:42:52.147137+00:00
-- url     : https://prove2.me/theorems/c42da96c-5f70-580d-9f8d-23c33b5fbc83
-- title:
--   Two-stage stochastic matrices inherit the IDP after a $2^{(rU)^{O(r^2)}}\cdot N$ dilation from their blocks (Ligthart, Lemma 14)
-- statement:
--   Let $r,U,N$ be positive integers (here $r=0$ is also allowed). There is a positive integer
--
--   $$M\le(r+1)\big((2U+1)^r+1\big)\cdot16^{2((r+1)U)^{(r+1)^2}}\cdot N=2^{(rU)^{O(r^2)}}\cdot N$$
--
--   with the following property. Consider a two-stage stochastic matrix
--
--   $$A=\begin{bmatrix}C_1&D_1&&\\ \vdots&&\ddots&\\ C_n&&&D_n\end{bmatrix},\qquad C_i\in\mathbb Z^{t_i\times r},\ D_i\in\mathbb Z^{t_i\times s_i},$$
--
--   and suppose every block $[C_i,D_i]$
--
--   1. has the integer decomposition property after an $N$-dilation: for all $k\ge1$ and $b$, every $y\in\mathbb Z_{\ge0}^{r+s_i}$ with $[C_i,D_i]\,y=kN\,b$ is a sum of $k$ vectors $y^l\in\mathbb Z_{\ge0}^{r+s_i}$ with $[C_i,D_i]\,y^l=Nb$; and
--   2. has $\ell_\infty$-Graver complexity at most $U$: every integer kernel vector of $[C_i,D_i]$ is a sign-compatible (conformal) sum of kernel vectors with entries bounded by $U$ in absolute value.
--
--   Then $A$ has the integer decomposition property after an $M$-dilation. That is, for every $k\ge1$, every right-hand side $b=(b_1,\dots,b_n)$ and every $x=(v,x_1,\dots,x_n)\ge0$ with $C_iv+D_ix_i=kM\,b_i$ for all $i$, there are $(v^j,x^j_1,\dots,x^j_n)\ge0$, $j\in[k]$, with
--
--   $$C_iv^j+D_ix^j_i=M\,b_i\quad(i\in[n],\ j\in[k]),\qquad \sum_jv^j=v,\qquad \sum_jx^j_i=x_i .$$
--
--   This lemma drives the induction on topological height in the proof of Corollary 15: matrices of bounded primal treedepth and bounded coefficients have the IDP after a bounded dilation.
--
--   **Formalization Note** The block hypotheses are stated directly for the matrices $[C_i,D_i]$ (`Matrix.fromCols`) instead of for a class $\mathcal A'$, and $g_\infty([C_i,D_i])\le U$ is phrased as the conformal decomposition property it provides. The bound on $M$ is the explicit form of $2^{(rU)^{O(r^2)}}N$ obtained from Lemma 25.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, Section 2.2, p. 13, Lemma 14 (matrices of the form (3), p. 5); proof in Appendix B, pp. 34–35, via Lemma 25 and Lemma 11. Cited as [Lig26] in the mission source; used for Corollary 15 and Proposition 11 (primal treedepth case).

import Mathlib

open Matrix

namespace IDPDilation

theorem lemma_14 (r U N : ℕ) (hN : 0 < N) : ∃ M : ℕ, 0 < M ∧
    M ≤ (r + 1) * ((2 * U + 1) ^ r + 1) * 16 ^ (2 * ((r + 1) * U) ^ ((r + 1) ^ 2)) * N ∧
    ∀ (n : ℕ) (t s : Fin n → ℕ) (C : (i : Fin n) → Matrix (Fin (t i)) (Fin r) ℤ)
      (D : (i : Fin n) → Matrix (Fin (t i)) (Fin (s i)) ℤ),
      (∀ i (k : ℕ), 0 < k → ∀ (b : Fin (t i) → ℤ) (y : Fin r ⊕ Fin (s i) → ℤ), 0 ≤ y →
        Matrix.fromCols (C i) (D i) *ᵥ y = ((k * N : ℕ) : ℤ) • b →
        ∃ ys : Fin k → Fin r ⊕ Fin (s i) → ℤ,
          (∀ l, 0 ≤ ys l ∧ Matrix.fromCols (C i) (D i) *ᵥ ys l = (N : ℤ) • b) ∧ ∑ l, ys l = y) →
      (∀ i (y : Fin r ⊕ Fin (s i) → ℤ), Matrix.fromCols (C i) (D i) *ᵥ y = 0 →
        ∃ gs : List (Fin r ⊕ Fin (s i) → ℤ),
          (∀ g ∈ gs, Matrix.fromCols (C i) (D i) *ᵥ g = 0 ∧
            (∀ j, 0 ≤ g j * y j ∧ |g j| ≤ |y j|) ∧ ∀ j, |g j| ≤ (U : ℤ)) ∧ gs.sum = y) →
      ∀ (k : ℕ), 0 < k → ∀ (b : (i : Fin n) → Fin (t i) → ℤ) (v : Fin r → ℤ)
        (x : (i : Fin n) → Fin (s i) → ℤ), 0 ≤ v → (∀ i, 0 ≤ x i) →
        (∀ i, C i *ᵥ v + D i *ᵥ x i = ((k * M : ℕ) : ℤ) • b i) →
        ∃ (vs : Fin k → Fin r → ℤ) (xs : Fin k → (i : Fin n) → Fin (s i) → ℤ),
          (∀ j, 0 ≤ vs j) ∧ (∀ j i, 0 ≤ xs j i) ∧
          (∀ j i, C i *ᵥ vs j + D i *ᵥ xs j i = (M : ℤ) • b i) ∧
          ∑ j, vs j = v ∧ ∀ i, ∑ j, xs j i = x i := by sorry

end IDPDilation

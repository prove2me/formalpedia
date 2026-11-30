-- Prove2me | Theorems.hex_77.hex_12.Thm_IDPDilation_theorem_3_global_encoding
-- name    : IDPDilation.theorem_3_global_encoding
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:05:54.53717+00:00
-- url     : https://prove2.me/theorems/77123682-5db1-4d7e-99de-b35bf4f6f0d2
-- title:
--   Aggregated global variable $y=x_1+\dots+x_n$ and its $2t+2r$ constraints $Vy\le w$ (proof of Lig26 Theorem 3)
-- statement:
--   Let $B\in\mathbb Z^{r\times t}$, $D_1,\dots,D_n\in\mathbb Z^{s\times t}$, $b_0\in\mathbb Z^r$, $b_i\in\mathbb Z^s$, and local bounds $l_i,u_i\in\mathbb Z^t$ for $i\in[n]$. Consider the $n$-fold system (6) of [Lig26]:
--
--   $$Bx_1+\dots+Bx_n=b_0,\qquad D_ix_i=b_i\ (i\in[n]).$$
--
--   1. **Reformulation with a global variable.** For every $x=(x_1,\dots,x_n)$, $x$ satisfies (6) if and only if there is $y\in\mathbb Z^t$ with
--   $$-y+x_1+\dots+x_n=0,\qquad D_ix_i=b_i\ (i\in[n]),\qquad By=b_0 .$$
--   This is the system $Cy+Ax=[0;b_1;\dots;b_n]$ with $C=-I$ and the $n$-fold matrix (19), together with a global constraint on $y$.
--
--   2. **Encoding of the global constraints.** There are $V\in\mathbb Z^{(2t+2r)\times t}$ and $w\in\mathbb Z^{2t+2r}$ such that for all $y\in\mathbb Z^t$
--   $$Vy\le w\iff \Big(\sum_i l_i\le y\le\sum_i u_i\ \text{ and }\ By=b_0\Big),$$
--   and $Vy\le w$ holds for $y=x_1+\dots+x_n$ whenever $x$ satisfies (6) and $l_i\le x_i\le u_i$ for all $i$.
--
--   In the proof of Theorem 3 these two facts place the $n$-fold IP (6) into the framework of Lemma 18, with $d=t$ global variables, $\ell=2t+2r$ constraints $Vy\le w$, and the $n$-fold matrix (19) as second-stage matrix.
--
--   **Formalization Note** The $2t+2r$ rows of $V$ are indexed by $([t]\sqcup[t])\sqcup([r]\sqcup[r])$. Matrix–vector products are `Matrix.mulVec`.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, Section 3, pp. 23–24, proof of Theorem 3: 'We apply Lemma 18 to the n-fold matrix A = [I ⋯ I; D1; ⋱; Dn] (19), the linking matrix C = −I, d = t, right-hand side vector b = [0; b1; …; bn] … Note that any feasible solution x in (6) satisfies l1 + ⋯ + ln ≤ y ≤ u1 + ⋯ + un for y = x1 + ⋯ + xn. We can encode these bounds on y and the global constraints Bx1 + ⋯ + Bxn = b0 = By in V y ≤ w with 2t + 2r constraints.'

import Mathlib

namespace IDPDilation

theorem theorem_3_global_encoding {n r s t : ℕ} (B : Matrix (Fin r) (Fin t) ℤ)
    (D : Fin n → Matrix (Fin s) (Fin t) ℤ) (b0 : Fin r → ℤ) (b : Fin n → Fin s → ℤ)
    (l u : Fin n → Fin t → ℤ) :
    (∀ x : Fin n → Fin t → ℤ,
      ((∑ i, B.mulVec (x i) = b0) ∧ ∀ i, (D i).mulVec (x i) = b i) ↔
        ∃ y : Fin t → ℤ, -y + ∑ i, x i = 0 ∧ (∀ i, (D i).mulVec (x i) = b i) ∧ B.mulVec y = b0) ∧
    ∃ (V : Matrix ((Fin t ⊕ Fin t) ⊕ (Fin r ⊕ Fin r)) (Fin t) ℤ)
      (w : (Fin t ⊕ Fin t) ⊕ (Fin r ⊕ Fin r) → ℤ),
      (∀ y : Fin t → ℤ, (∀ q, V.mulVec y q ≤ w q) ↔
        ((∀ k, ∑ i, l i k ≤ y k ∧ y k ≤ ∑ i, u i k) ∧ B.mulVec y = b0)) ∧
      ∀ x : Fin n → Fin t → ℤ, (∀ i k, l i k ≤ x i k ∧ x i k ≤ u i k) →
        ∑ i, B.mulVec (x i) = b0 → ∀ q, V.mulVec (∑ i, x i) q ≤ w q := by sorry

end IDPDilation

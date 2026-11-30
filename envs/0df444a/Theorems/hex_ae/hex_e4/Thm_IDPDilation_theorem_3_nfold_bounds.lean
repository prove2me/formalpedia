-- Prove2me | Theorems.hex_ae.hex_e4.Thm_IDPDilation_theorem_3_nfold_bounds
-- name    : IDPDilation.theorem_3_nfold_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:40:37.21562+00:00
-- url     : https://prove2.me/theorems/aee4289d-9ddc-5011-96d9-b4f5ee02635f
-- title:
--   Bounds on the aggregated variable and on $\|A\|_\infty$ for the $n$-fold matrix (19) (proof of Lig26 Theorem 3)
-- statement:
--   Let $D_1,\dots,D_n\in\{-\Delta,\dots,\Delta\}^{s\times t}$ and let
--
--   $$A=\begin{pmatrix} I_t & I_t & \cdots & I_t\\ D_1 & & & \\ & D_2 & & \\ & & \ddots & \\ & & & D_n\end{pmatrix}\in\mathbb Z^{(t+ns)\times nt}$$
--
--   be the $n$-fold matrix (19) of [Lig26]. Let $l_i,u_i\in\mathbb Z^t$ be local bounds with $\|u_i-l_i\|_\infty\le R$, or more precisely $(u_i)_k-(l_i)_k\le R$ for all $i,k$. Then:
--
--   1. every $x=(x_1,\dots,x_n)$ with $l_i\le x_i\le u_i$ has aggregated global variable $y=x_1+\dots+x_n$ satisfying
--   $$l_1+\dots+l_n\le y\le u_1+\dots+u_n ;$$
--   2. the box of item 1 has width at most $nR$ in every coordinate: $\big(\sum_i u_i-\sum_i l_i\big)_k\le nR$;
--   3. every row of $A$ has absolute row sum at most $n+t\Delta$, i.e. the induced norm satisfies $\|A\|_\infty\le n+t\Delta$.
--
--   In the proof of Theorem 3 of [Lig26] these facts supply the ball radius $\rho\le n\max_i\|u_i-l_i\|_\infty$ (so $\log\rho\le\log n+L$) and the norm bound $U$ needed to apply Lemma 18.
--
--   **Formalization Note** The rows of $A$ are indexed by $[t]\sqcup([n]\times[s])$ and the columns by $[n]\times[t]$; $A$ is specified entrywise by hypotheses. The source writes $\|A\|_\infty\le n+s\Delta$; the absolute row sums of the rows of $D_i$ are bounded by $t\Delta$, not $s\Delta$, so item 3 uses $n+t\Delta$ (see `IDPDilation.theorem_3_norm_bound_sharp`).
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, Section 3, pp. 23–24, proof of Theorem 3, matrix (19) A = [I ⋯ I; D1; ⋱; Dn]: 'any feasible solution x in (6) satisfies l1 + ⋯ + ln ≤ y ≤ u1 + ⋯ + un for y = x1 + ⋯ + xn … {y : V y ≤ w} is contained in a ball of radius ρ = ‖Σ ui − Σ li‖∞ ≤ n max_i ‖ui − li‖∞ … we can estimate ‖A‖∞ ≤ n + s∆ =: U' (the induced norm ‖A‖∞ of Lemma 18; the correct row-sum bound proved here is n + t∆).

import Mathlib

namespace IDPDilation

theorem theorem_3_nfold_bounds {n s t : ℕ} (Δ : ℕ) (D : Fin n → Matrix (Fin s) (Fin t) ℤ)
    (hD : ∀ i a b, |D i a b| ≤ Δ) (l u : Fin n → Fin t → ℤ) (R : ℤ)
    (hR : ∀ i k, u i k - l i k ≤ R)
    (A : Matrix (Fin t ⊕ (Fin n × Fin s)) (Fin n × Fin t) ℤ)
    (hA1 : ∀ k i k', A (Sum.inl k) (i, k') = if k = k' then 1 else 0)
    (hA2 : ∀ i a i' b, A (Sum.inr (i, a)) (i', b) = if i = i' then D i a b else 0) :
    (∀ x : Fin n → Fin t → ℤ, (∀ i k, l i k ≤ x i k ∧ x i k ≤ u i k) →
      ∀ k, ∑ i, l i k ≤ ∑ i, x i k ∧ ∑ i, x i k ≤ ∑ i, u i k) ∧
    (∀ k, ∑ i, u i k - ∑ i, l i k ≤ n * R) ∧
    (∀ row, ∑ c, |A row c| ≤ n + t * Δ) := by sorry

end IDPDilation

-- Prove2me | Theorems.hex_87.hex_23.Thm_IDPDilation_lemma_25
-- name    : IDPDilation.lemma_25
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:40:42.686151+00:00
-- url     : https://prove2.me/theorems/87238909-7a90-57c5-9cb9-9fcb351fbce5
-- title:
--   Uniform partition of multisets of small vectors into blocks of size $N=2^{(m\Delta)^{O(m^2)}}$ (Ligthart, Lemma 25)
-- statement:
--   Let $m,\Delta\in\mathbb Z_{\ge0}$ and let $A\in\mathbb Z^{m\times n}$ be the matrix whose columns are exactly the $n=(2\Delta+1)^m$ vectors of $\{-\Delta,-\Delta+1,\dots,\Delta\}^m$. There is a positive integer
--
--   $$N\ \le\ (m+1)\big((2\Delta+1)^m+1\big)\cdot16^{2((m+1)\Delta)^{(m+1)^2}}=2^{(m\Delta)^{O(m^2)}}$$
--
--   such that the following holds. For all $k\in\mathbb Z_{\ge0}$ and $b\in\mathbb Z^m$ there exist $b^1,\dots,b^k\in\mathbb Z^m$ such that every $x\in\mathbb Z^n_{\ge0}$ with
--
--   $$\|x\|_1=kN\qquad\text{and}\qquad Ax=b$$
--
--   can be decomposed as $x=x^1+\dots+x^k$ with $x^i\in\mathbb Z^n_{\ge0}$, $\|x^i\|_1=N$ and $Ax^i=b^i$ for $i\in[k]$.
--
--   In words, a multiset of $kN$ vectors from $\{-\Delta,\dots,\Delta\}^m$ splits into $k$ submultisets of size $N$ each, with sums $b^1,\dots,b^k$ that depend only on the total sum $b$ and not on the multiset. In the proof of Lemma 14 this is applied to the first-stage projections of block subsolutions, to show the integer decomposition property after dilation for two-stage stochastic and primal-treedepth matrices (Corollary 15).
--
--   **Formalization Note** Vectors $x$ are indexed by $\kappa\in\{0,\dots,2\Delta\}^m$, the column for $\kappa$ being $\kappa-\Delta\mathbf 1$, so $\|x\|_1=\sum_\kappa x_\kappa$. The source writes $N=2^{(m\Delta)^{O(m^2)}}$; here the bound is explicit.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, Appendix B, p. 32, Lemma 25 (variant of the vector rearrangement lemmata of Cslovjecsek et al. [16] and [29]); proof pp. 33–34 via Claim 25.1 with N = N''·N'. Cited as [Lig26] in the mission source; used for Lemma 14 and Corollary 15.

import Mathlib

namespace IDPDilation

theorem lemma_25 (m Δ : ℕ) : ∃ N : ℕ, 0 < N ∧
    N ≤ (m + 1) * ((2 * Δ + 1) ^ m + 1) * 16 ^ (2 * ((m + 1) * Δ) ^ ((m + 1) ^ 2)) ∧
    ∀ (k : ℕ) (b : Fin m → ℤ), ∃ bs : Fin k → Fin m → ℤ,
      ∀ x : (Fin m → Fin (2 * Δ + 1)) → ℕ,
        ∑ κ, x κ = k * N → (∀ i, ∑ κ, (x κ : ℤ) * ((κ i : ℤ) - Δ) = b i) →
        ∃ xs : Fin k → (Fin m → Fin (2 * Δ + 1)) → ℕ, (∀ κ, ∑ l, xs l κ = x κ) ∧
          ∀ l, ∑ κ, xs l κ = N ∧ ∀ i, ∑ κ, (xs l κ : ℤ) * ((κ i : ℤ) - Δ) = bs l i := by sorry

end IDPDilation

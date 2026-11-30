-- Prove2me | Theorems.hex_7f.hex_f9.Thm_FoundationsML_MultiClass_gamma_margin_empirical_to_true_comparison
-- name    : FoundationsML.MultiClass.gamma_margin_empirical_to_true_comparison
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:50:29.705131+00:00
-- url     : https://prove2.me/theorems/7ff90310-6552-5bf0-8090-1fe4073fa4fb
-- title:
--   Empirical vs true $\gamma$-margin: $A^{-1}\hat\delta_n(\gamma)\le\delta_n(\gamma)$ off the (3.15) event (Koltchinskii–Panchenko, proof of Theorem 5)
-- statement:
--   This theorem is the deterministic heart of Koltchinskii and Panchenko's proof of Theorem 5. It shows that, outside the exceptional event controlled in (3.15), the empirical $\gamma$-margin of a classifier cannot exceed its true $\gamma$-margin by more than a constant factor.
--
--   Let $\gamma>0$ and $n\ge1$. Let $p,q:\mathbb R\to\mathbb R$ be nondecreasing with $q\ge0$; in the paper $p(\delta)=P\{f\le\delta\}$ and $q(\delta)=P_n\{f\le\delta\}$. Define the true and empirical $\gamma$-margins
--   $$
--   \delta_n(\gamma)=\sup\{\delta\in(0,1):\ \delta^\gamma p(\delta)\le n^{-1+\gamma/2}\},\qquad\hat\delta_n(\gamma)=\sup\{\delta\in(0,1):\ \delta^\gamma q(\delta)\le n^{-1+\gamma/2}\},
--   $$
--   with the convention $\sup\emptyset=0$. Consider the dyadic scales and levels
--   $$
--   \delta_j=2^{-2j/\gamma},\qquad\varepsilon_j=n^{\gamma/2-1}4^{\,j}\qquad(j\ge0).
--   $$
--   Let $A,A'$ be constants with $A\ge2\cdot2^{2/\gamma}$ and $A^\gamma\ge4A'$. Suppose that for every $j\ge0$,
--   $$
--   q(\delta_j)\le\varepsilon_j\quad\Longrightarrow\quad p(\delta_j/2)<A'\varepsilon_j .
--   $$
--   This is the complement of the event in (3.15), which Theorem 6 shows to be unlikely. Then
--   $$
--   A^{-1}\hat\delta_n(\gamma)\le\delta_n(\gamma).
--   $$
--
--   This is the left inequality $A^{-1}\hat\delta_n(\gamma;f)\le\delta_n(\gamma;f)$ of Theorem 5, holding simultaneously for all $f$ on the good event.
--
--   **Formalization Note** The suprema are `sSup` over subsets of $(0,1)$, with Lean's convention $\sup\emptyset=0$. The constants $A,A'$ are one explicit admissible choice; the paper only says "for the proper choice of a constant $A$".
-- source:
--   Koltchinskii and Panchenko, Empirical margin distributions and bounding the generalization error of combined classifiers, Ann. Statist. 30(1) (2002); arXiv:math/0405343, https://arxiv.org/abs/math/0405343, Section 3, definitions of delta_n(gamma; f), hat delta_n(gamma; f) (p. 11) and proof of Theorem 5, p. 16: delta_j := 2^{-2j/gamma}, eps_j; 'If for some j >= 1, we have hat delta_n(gamma; f) in (delta_j, delta_{j-1}], then by definition ... P_n{f <= delta_j} <= eps_j. Suppose that ... A^{-1} hat delta_n(gamma; f) <= delta_n(gamma; f) fails. Then ... P{f <= delta_j/2} >= P{f <= delta_{j-1}/A} >= ... >= A' eps_j'

import Mathlib

namespace FoundationsML.MultiClass

open Real
theorem gamma_margin_empirical_to_true_comparison (γ : ℝ) (hγ0 : 0 < γ) (n : ℕ) (hn : 0 < n) (p q : ℝ → ℝ)
    (hp : Monotone p) (hq : Monotone q) (hq0 : ∀ x, 0 ≤ q x) (A A' : ℝ)
    (hA : 2 * (2 : ℝ) ^ (2 / γ) ≤ A) (hAA' : 4 * A' ≤ A ^ γ)
    (hgood : ∀ j : ℕ, q ((2 : ℝ) ^ (-(2 * (j : ℝ) / γ))) ≤ (n : ℝ) ^ (γ / 2 - 1) * 4 ^ j →
      p ((2 : ℝ) ^ (-(2 * (j : ℝ) / γ)) / 2) < A' * ((n : ℝ) ^ (γ / 2 - 1) * 4 ^ j)) :
    A⁻¹ * sSup {d : ℝ | d ∈ Set.Ioo 0 1 ∧ d ^ γ * q d ≤ (n : ℝ) ^ (-1 + γ / 2)} ≤
      sSup {d : ℝ | d ∈ Set.Ioo 0 1 ∧ d ^ γ * p d ≤ (n : ℝ) ^ (-1 + γ / 2)} := by sorry

end FoundationsML.MultiClass

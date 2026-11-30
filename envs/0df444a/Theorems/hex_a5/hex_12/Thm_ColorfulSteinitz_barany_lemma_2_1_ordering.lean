-- Prove2me | Theorems.hex_a5.hex_12.Thm_ColorfulSteinitz_barany_lemma_2_1_ordering
-- name    : ColorfulSteinitz.barany_lemma_2_1_ordering
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:42:37.56911+00:00
-- url     : https://prove2.me/theorems/a512168c-7ede-5457-93a1-e72e481ed4b3
-- title:
--   Bárány Lemma 2.1: sequence sign bounds transfer to matrices
-- statement:
--   Let $E$ be a real normed space and let $L,V\in\mathbb R$. Assume the following sign property for sequences: for every $N$ and all vectors $w_1,\dots,w_N\in E$ with $\|w_i\|\le L$ there are signs $\varepsilon_1,\dots,\varepsilon_N\in\{-1,1\}$ with
--
--   $$\Big\|\sum_{i=1}^m\varepsilon_iw_i\Big\|\le V\qquad\text{for all }m\in\{0,\dots,N\}.$$
--
--   Then the same holds for matrices. For every $k\times p$ matrix $B=\{b^j_i\}$ with entries $b^j_i\in E$, $\|b^j_i\|\le L$, there is a sign matrix $\varepsilon=\{\varepsilon^j_i\}\in\{-1,1\}^{k\times p}$ with
--
--   $$\|\sigma_m(B^\varepsilon)\|=\Big\|\sum_{j=1}^k\sum_{i=1}^m\varepsilon^j_ib^j_i\Big\|\le V\qquad\text{for all }m\in\{0,\dots,p\}.$$
--
--   This is the argument of Lemma 2.1 in Bárány's matrix version of the Steinitz lemma. Order the entries column by column, $b^1_1,\dots,b^k_1,b^1_2,\dots,b^k_p$, and apply the sequence statement. Every column-prefix sum $\sigma_m(B^\varepsilon)$ is then a partial sum of the signed sequence. With the Bárány–Grinberg sign theorem (Theorem 2.1, $V=(2d-1)L$ in a $d$-dimensional normed space) it gives $V(K)\le2d-1$. Together with Theorem 2.2 this yields the matrix Steinitz bound used for the colourful Steinitz lemma in the proximity arguments behind the 4-block IP algorithm.
--
--   **Formalization Note** The norm is that of an arbitrary real normed space (Bárány takes the norm on $\mathbb R^d$ with unit ball $K$, i.e. $L=1$). Prefix sums are written as sums over indices $i<m$ of $\mathrm{Fin}\,p$.
-- source:
--   I. Bárány, A matrix version of the Steinitz lemma, arXiv:2308.10102v2, p. 3, Lemma 2.1 and its proof: 'Consider the following ordering of the entries of B: b^1_1, b^2_1, ..., b^k_1, b^1_2, ..., b^k_2, ..., b^k_{n−1}, b^1_n, ..., b^k_n and apply Theorem 2.1 to this sequence. You get signs ε^j_i such that all partial sums with the ε^j_i coefficients have norm at most 2d − 1. Every σ_m(B^ε) is a partial sum of this form, so V(B) ≤ 2d − 1.' (Cited as [8] for the colorful Steinitz lemma, Lemma 10, in Ligthart, used by Koutecký–Lassota–Ligthart, 4-Block IP is in FPT.)

import Mathlib

namespace ColorfulSteinitz

theorem barany_lemma_2_1_ordering {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L V : ℝ)
    (hseq : ∀ (N : ℕ) (w : Fin N → E), (∀ i, ‖w i‖ ≤ L) →
      ∃ ε : Fin N → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) ∧ ∀ m : ℕ, m ≤ N →
        ‖∑ i ∈ Finset.univ.filter (fun i : Fin N => (i : ℕ) < m), ε i • w i‖ ≤ V)
    (k p : ℕ) (b : Fin k → Fin p → E) (hb : ∀ j i, ‖b j i‖ ≤ L) :
    ∃ ε : Fin k → Fin p → ℝ, (∀ j i, ε j i = 1 ∨ ε j i = -1) ∧ ∀ m : ℕ, m ≤ p →
      ‖∑ j, ∑ i ∈ Finset.univ.filter (fun i : Fin p => (i : ℕ) < m), ε j i • b j i‖ ≤ V := by
  sorry

end ColorfulSteinitz

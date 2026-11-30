-- Prove2me | Theorems.hex_90.hex_62.Thm_ColorfulSteinitz_barany_theorem_1_3
-- name    : ColorfulSteinitz.barany_theorem_1_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:48:11.635925+00:00
-- url     : https://prove2.me/theorems/9062eb67-ecab-5b2a-b0a6-4765a0bc95b5
-- title:
--   Bárány Theorem 1.3: matrix Steinitz lemma with bound $\min\{dk,4d-2\}$
-- statement:
--   Let $E$ be a real normed space of dimension $d\ge1$, $L\ge0$, and let $A=\{a^j_i\}$ be a $k\times n$ matrix with entries $a^j_i\in E$, $\|a^j_i\|\le L$, whose total sum vanishes: $\sigma_n(A)=\sum_{j=1}^k\sum_{i=1}^na^j_i=0$. Then there is a row-permuted copy $C$ of $A$, i.e. permutations $\pi_1,\dots,\pi_k$ of $\{1,\dots,n\}$ with $c^j_i=a^j_{\pi_j(i)}$, such that
--
--   $$\|\sigma_m(C)\|=\Big\|\sum_{j=1}^k\sum_{i=1}^ma^j_{\pi_j(i)}\Big\|\le\min\{dk,\ 4d-2\}\,L\qquad\text{for every }m\in\{0,\dots,n\}.$$
--
--   This is Theorem 1.3 of Bárány, the matrix version of the Steinitz lemma. It sharpens the colourful Steinitz lemma of Oertel–Paat–Weismantel (Theorem 1.1, constant $\min\{dk,40d^5\}$). The colourful Steinitz lemma is the key tool (Lemma 10 in Ligthart) for the dilation and proximity bounds that underlie the 4-block IP algorithm of Koutecký–Lassota–Ligthart.
--
--   **Formalization Note** Bárány states it for the norm on $\mathbb R^d$ with unit ball $K$ ($L=1$); here $E$ is any $d$-dimensional real normed space and the entry bound is a general $L\ge0$.
-- source:
--   I. Bárány, A matrix version of the Steinitz lemma, arXiv:2308.10102v2, p. 2, Theorem 1.3: 'For every A ∈ A(K) with σ_n(A) = 0 there is a row-permuted copy, C, of A such that ∥σ_m(C)∥ ≤ min{dk, 4d − 2} for every m ∈ [n].' (dk from the Steinitz lemma with Grinberg–Sevastyanov constant d applied to column sums; 4d−2 from Theorem 2.2 and Lemma 2.1.) Cited as [8] for the colorful Steinitz lemma (Lemma 10) in Ligthart, used by Koutecký–Lassota–Ligthart, 4-Block IP is in FPT.

import Mathlib

namespace ColorfulSteinitz

theorem barany_theorem_1_3 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (d : ℕ) (hd : Module.finrank ℝ E = d) (hd1 : 1 ≤ d) (k n : ℕ)
    (a : Fin k → Fin n → E) (L : ℝ) (hL0 : 0 ≤ L) (hL : ∀ j i, ‖a j i‖ ≤ L)
    (hsum : ∑ j, ∑ i, a j i = 0) :
    ∃ π : Fin k → Equiv.Perm (Fin n), ∀ m : ℕ, m ≤ n →
      ‖∑ j, ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < m), a j (π j i)‖ ≤
        min ((d : ℝ) * k) (4 * d - 2) * L := by
  sorry

end ColorfulSteinitz

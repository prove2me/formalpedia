-- Prove2me | Theorems.hex_74.hex_67.Thm_ProperEqExtensive_Sec4_lemma_4_6_window
-- name    : ProperEqExtensive.Sec4.lemma_4_6_window
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:26:27.230872+00:00
-- url     : https://prove2.me/theorems/7467a5ce-1b90-5a43-a7a6-f4b55259a695
-- title:
--   Lemma 4.6 slot window: $x^*[\sigma]/(4N^2d)\le\lambda^*(s)\le2x^*[\sigma]$
-- statement:
--   Let $N,d\ge1$. Let $x=x^*[\sigma]$, $\ell_\sigma=\lambda(s_\sigma)$, $\ell_s=\lambda(s)$ and $\ell^*_s=\lambda^*(s)$ be real numbers such that:
--
--   1. $x\le N\ell_\sigma$ and $\ell_\sigma\le x$ (Lemma 4.3(1));
--   2. $\ell_\sigma/(2Nd)<\ell_s$, meaning $s\in S^*$, i.e. $\lambda(s)>\bar\lambda(s)$ with $\sigma$ the minimizing sequence of Lemma 4.5;
--   3. $\ell_s\le\ell_\sigma$ ($s$ plays to $\sigma$ and $s_\sigma$ is the most likely such vertex);
--   4. $\ell_s/2\le\ell^*_s\le2\ell_s$ (the adjusted distribution $\lambda^*$ is within a factor $2$ of $\lambda$ on $S^*$).
--
--   Then $\lambda^*(s)$ lies in the "slot" of $\sigma$:
--
--   $$\frac{x^*[\sigma]}{4N^2d}\ \le\ \lambda^*(s)\ \le\ 2\,x^*[\sigma].$$
--
--   This is the displayed chain of inequalities in the proof of Lemma 4.6. It places every $\lambda^*(s)$, $s\in S^*$, in a multiplicative window of width $8N^2d$ around $x^*[\sigma]$. Together with the slot-separation step this yields the $\varepsilon$-proper condition once $\hat\varepsilon\le\varepsilon/(8N^2d)$.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), proof of Lemma 4.6, displayed chain, p. 13 (PDF p. 15).

import Mathlib

namespace ProperEqExtensive.Sec4

theorem lemma_4_6_window (N d : ℕ) (hN : 1 ≤ N) (hd : 1 ≤ d) (x lσ ls ls' : ℝ)
    (h1 : x ≤ N * lσ) (h2 : lσ ≤ x) (hS : lσ / (2 * N * d) < ls) (h3 : ls ≤ lσ)
    (h4 : ls / 2 ≤ ls') (h5 : ls' ≤ 2 * ls) :
    x / (4 * (N : ℝ) ^ 2 * d) ≤ ls' ∧ ls' ≤ 2 * x := by sorry

end ProperEqExtensive.Sec4

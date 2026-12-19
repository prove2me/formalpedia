-- Prove2me | Theorems.hex_a4.hex_84.Thm_ProperEqExtensive_Sec4_lemma_4_3_three
-- name    : ProperEqExtensive.Sec4.lemma_4_3_three
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:47:10.818587+00:00
-- url     : https://prove2.me/theorems/a48431bc-aed8-5433-b9ff-e7f34c1d4d45
-- title:
--   Lemma 4.3(3): $\langle s_\sigma,u\rangle=u^*(\sigma)$ from items 1–2 when $\hat\varepsilon<1/N^2$
-- statement:
--   Let $N\ge1$, $x=x^*[\sigma]>0$, $\ell=\lambda(s_\sigma)$, and $\hat\varepsilon<1/N^2$. Let $u_s=\langle s_\sigma,u\rangle$ and $u_\sigma=u^*(\sigma)$, with $u_s\le u_\sigma$. Assume:
--
--   1. $\ell\ge x/N$ (Lemma 4.3, item 1);
--   2. if $u_s<u_\sigma$ then $\ell\le\hat\varepsilon\,x$ (Lemma 4.3, item 2, for $s=s_\sigma$).
--
--   Then
--
--   $$\langle s_\sigma,u\rangle=u^*(\sigma).$$
--
--   This is item 3 of Lemma 4.3, which "follows immediately from the first two, by taking $\hat\varepsilon<1/N^2$". The most likely pure strategy through $\sigma$ is a best response subject to playing to $\sigma$. These vertices $s_\sigma$ serve as the anchors $B_s$ in Lemmas 4.4–4.6.
--
--   **Formalization Note** The upper bound $u_s\le u_\sigma$ holds by definition of $u^*(\sigma)$ as the maximum utility over strategies playing to $\sigma$; it is taken as a hypothesis.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Lemma 4.3 item 3 and its proof ("The third claim follows immediately from the first two, by taking ε̂ < 1/N²"), p. 11 (PDF p. 13).

import Mathlib

namespace ProperEqExtensive.Sec4

theorem lemma_4_3_three (N : ℕ) (hN : 1 ≤ N) (x l εh uσ us : ℝ) (hx : 0 < x)
    (h1 : x / N ≤ l) (hεh : εh < 1 / (N : ℝ) ^ 2)
    (h2 : us < uσ → l ≤ εh * x) (hle : us ≤ uσ) : us = uσ := by sorry

end ProperEqExtensive.Sec4

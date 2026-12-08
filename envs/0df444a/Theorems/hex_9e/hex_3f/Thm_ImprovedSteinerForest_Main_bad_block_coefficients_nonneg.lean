-- Prove2me | Theorems.hex_9e.hex_3f.Thm_ImprovedSteinerForest_Main_bad_block_coefficients_nonneg
-- name    : ImprovedSteinerForest.Main.bad_block_coefficients_nonneg
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:22:32.720356+00:00
-- url     : https://prove2.me/theorems/9e3f3f59-0433-571d-a2bd-cdefc72e60c3
-- title:
--   Lemma 8.1, bad-block part: all bad-block coefficients are nonnegative
-- statement:
--   Use the 72 fixed positive rational weights of Appendix F of *Improved Steiner Forest Approximation via Cut Spaces*, with every tabulated numerator divided by $10^{14}$. The quantities $w_b,w_s,w_r,w_p$ are the budget, size, rounding and pair weights. Menu row $i$ has weight $\omega_i$, menu $(u_i,v_i)$, reference rule $D_i$, and charge $\kappa_i$. All algorithm parameters and rational bounds are those of Section 8.1: $g=1943/1000$, $\varepsilon=6005367/10^8$, $\eta=10^{-6}$, $b=2611195029/10^{10}$ and $\overline a=2798113338/10^{10}$.
--
--   For a bad block, let $n\ge2$ be its number of reference moats. Let $\beta_i(n)$ be the common bad-block remainder for rule $D_i$, rank bound $v_i$ and charge $\kappa_i$, as defined in equations (7.1)-(7.2). Define the expanded coefficient from equation (F.2):
--   $$
--   c^B_n=w_s-2\varepsilon w_b+
--   \left[-\overline a-\eta+b\left(2-\frac2n\right)\right]w_r
--   +\left[(g-1)\mathbf1_{n=2}+\frac{4(g-1)}3\mathbf1_{n=3}+\frac{3g-4}{n}\mathbf1_{n\ge4}\right]w_p
--   -\sum_i\frac{\omega_i\beta_i(n)}{u_i n}.
--   $$
--   Then
--   $$c^B_n\ge0\qquad\text{for every integer }n\ge2.$$
--
--   This is the bad-block part of the exact coefficient certificate in Lemma 8.1. It ensures that every integrated bad-block count has a nonnegative coefficient in the weighted inequality.
--
--   **Formalization Note.** The coefficient is the existing function `cB` in `ImprovedSteinerForest.Main.Certificate`, including the supremum in the small-size bad-block remainder and its large-size formula.
-- source:
--   Cheshm Jahan, Keshavarz Hedayati, Safari, Shahrezaei, Improved Steiner Forest Approximation via Cut Spaces, Lemma 8.1 (p. 40), Appendix F.1, equations (F.1)-(F.2) (p. 65), Appendix F.2 (pp. 66-67), with score bounds in Section 7 and Appendix D. https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1682.pdf

import Definitions.hex_79.hex_bf.Def_ImprovedSteinerForest_Main_Certificate
open ImprovedSteinerForest.Main.Certificate

theorem ImprovedSteinerForest.Main.bad_block_coefficients_nonneg (n : ℕ) (hn : 2 ≤ n) : 0 ≤ cB n := by sorry

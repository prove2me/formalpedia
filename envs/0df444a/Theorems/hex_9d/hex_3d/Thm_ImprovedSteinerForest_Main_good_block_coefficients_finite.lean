-- Prove2me | Theorems.hex_9d.hex_3d.Thm_ImprovedSteinerForest_Main_good_block_coefficients_finite
-- name    : ImprovedSteinerForest.Main.good_block_coefficients_finite
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:31:05.089449+00:00
-- url     : https://prove2.me/theorems/9d3d9ced-fb58-51ed-a409-c728cf611af8
-- title:
--   Lemma 8.1, finite good-block check: nonnegativity for 2 ≤ n ≤ 82
-- statement:
--   Use the fixed rational weights, parameters and coefficient definitions of Lemma 8.1 and Appendix F.1-F.2 of *Improved Steiner Forest Approximation via Cut Spaces*. Write $c^G_{n,j}$ for the coefficient of the good-block count with state $(n,j)$, and $c^B_n$ for the coefficient of the bad-block count with size $n$. The coefficients use the rational bounds of Section 8.1, the 67 menu rows and the five distinguished rows, with every tabulated weight numerator divided by $10^{14}$.
--
--   For every pair of integers satisfying $2\le n\le82$ and $1\le j\le\lfloor n/2\rfloor$,
--   $$c^G_{n,j}\ge0.$$
--
--   These are the 1,681 good-block states in the finite calculation specified by the proof of Lemma 8.1. Together with the large-size nonnegativity statement for $n\ge82$, this component yields the good-block part of the complete certificate.
--
--   **Formalization Note.** The domain is encoded by natural numbers with $1\le j$ and $2j\le n$. The coefficient is the existing function cG in ImprovedSteinerForest.Main.Certificate.
-- source:
--   Cheshm Jahan, Keshavarz Hedayati, Safari, Shahrezaei, Improved Steiner Forest Approximation via Cut Spaces, Lemma 8.1 (statement p. 40, proof p. 41); Section 7.2, equations (7.1)-(7.2) (p. 37); Appendix F.1-F.2 (pp. 65-67). https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1682.pdf

import Definitions.hex_79.hex_bf.Def_ImprovedSteinerForest_Main_Certificate
open ImprovedSteinerForest.Main.Certificate

theorem ImprovedSteinerForest.Main.good_block_coefficients_finite (n j : ℕ) (hn : 2 ≤ n) (hmax : n ≤ 82) (hj : 1 ≤ j) (hjn : 2 * j ≤ n) : 0 ≤ cG n j := by sorry

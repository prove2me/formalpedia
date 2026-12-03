-- Prove2me | Theorems.hex_ac.hex_b6.Thm_ImprovedSteinerForest_Main_fixed_scalar_certificate
-- name    : ImprovedSteinerForest.Main.fixed_scalar_certificate
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:11:49.428714+00:00
-- url     : https://prove2.me/theorems/acb63974-fdb2-564d-a011-810d9e2b2ef9
-- title:
--   Lemma 8.1, fixed coefficient part: scalar nonnegativity, normalized cost weights and purchase-weight bound
-- statement:
--   Use the 72 fixed positive rational weights in Appendix F of *Improved Steiner Forest Approximation via Cut Spaces*, each obtained by dividing its displayed integer numerator by $10^{14}$. Write $w_g,w_r,w_p$ for the growth, rounding and pair weights, and $\omega_i$ for the 67 menu weights. Let
--   $$\nu=w_p+\sum_i\omega_i$$
--   be the total weight on purchase rows. Let $c_e,c_z,c_h$ be the scalar coefficients obtained by the expansion in Appendix F.1, using the rational bounds of Section 8.1, and write
--   $$R=2(1+\varepsilon)(w_g+w_r)+\eta w_r+g\nu-2\varepsilon w_b+4w_s.$$
--   Here $g=1943/1000$, $\varepsilon=6005367/10^8$, $\eta=10^{-6}$, while $w_b,w_s$ are the budget and size weights. Let
--   $$r^*=\frac{4857374427850411096559}{2500000000000000000000}.$$
--   Then all of the following fixed coefficient conditions hold:
--
--   1. The candidate-cost weights have unit total:
--      $$w_g+w_r+\nu=1.$$
--   2. Every scalar coefficient is nonnegative:
--      $$c_e\ge0,\qquad c_z\ge0,\qquad c_h\ge0.$$
--   3. The right-hand coefficient satisfies $R\le r^*$, and the purchase weight is
--      $$\nu=\frac{33801416789463}{10^{14}}<\frac7{20}.$$
--
--   These are the fixed scalar and normalization conditions in Lemma 8.1. Together with the separately indexed nonnegativity conditions for good and bad block coefficients, they give the complete weighted certificate used by the approximation analysis.
--
--   **Formalization Note.** The quantities are the existing expanded coefficient definitions in `ImprovedSteinerForest.Main.Certificate`. This statement is a component of Lemma 8.1 and does not assert the remaining inequalities indexed by block size.
-- source:
--   Cheshm Jahan, Keshavarz Hedayati, Safari, Shahrezaei, Improved Steiner Forest Approximation via Cut Spaces, Lemma 8.1 (p. 40), Section 8.1 (p. 39), Appendix F.1-F.2 (pp. 65-67). https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1682.pdf

import Definitions.hex_79.hex_bf.Def_ImprovedSteinerForest_Main_Certificate
open ImprovedSteinerForest.Main.Certificate

theorem ImprovedSteinerForest.Main.fixed_scalar_certificate :
    wg + wr + nu = 1 ∧ 0 ≤ cE ∧ 0 ≤ cZ ∧ 0 ≤ cH ∧
      rhsCoeff ≤ rStar ∧ nu = 33801416789463 / 10 ^ 14 ∧ nu < 7 / 20 := by sorry

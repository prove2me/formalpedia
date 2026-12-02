-- Prove2me | Theorems.hex_69.hex_36.Thm_LefebvreVariations_ramanujan_gamma_lower_bound
-- name    : LefebvreVariations.ramanujan_gamma_lower_bound
-- status  : Proved
-- author  : @Secousses
-- created : 2026-11-27T07:48:52.01592+00:00
-- url     : https://prove2.me/theorems/69365df7-682e-4068-8a0d-128a01cbc540
-- title:
--   Lefebvre's variations, No. 335 — on a theme by Ramanujan: Ramanujan's lower bound for the gamma function with the constant 1/100 holds for every x at least 1
-- statement:
--   For every real $x \ge 1$,
--   $$
--   \sqrt{\pi}\,\Bigl(\frac{x}{e}\Bigr)^{x}\Bigl(8x^{3}+4x^{2}+x+\tfrac{1}{100}\Bigr)^{1/6}\ <\ \Gamma(x+1).
--   $$
--
--   This is the lower half of Ramanujan's refinement of Stirling's formula, $\Gamma(x+1)=\sqrt{\pi}\,(x/e)^x\,(8x^3+4x^2+x+\theta_x)^{1/6}$ with $\tfrac1{100}<\theta_x<\tfrac1{30}$, which he stated without proof. At $x=1$ one has $\theta_1=e^6/\pi^3-13\approx 0.01120$, so the constant $1/100$ holds with some room on $[1,\infty)$.
--
--   **Formalization Note** `Real.Gamma (x + 1)` on the right, real power `^ ((1:ℝ)/6)` on the left (the base is positive for $x \ge 1$), and `(x / Real.exp 1) ^ x` is the real power with real exponent. The hypothesis `1 ≤ x` is the range proved in the literature; the inequality is strict.
--
--   **Why this is a variation.** Variation on RamanujanLostNotebook.PartIV.entry_4_5_1_a (Open on the platform, though proved in the literature by Karatsuba 2001), the two-sided bound for Gamma(x+1) on x >= 1. This is the lower half only (constant 1/100), exactly one conjunct of the parent's conjunction, so it is strictly smaller; the upper half is a separate statement. Truth: Karatsuba as reported in the abstract of Alzer (read) plus my own high-precision numerical scan; the book and Karatsuba's paper were not read.
--
--   **Attribution.** This statement belongs to *Lefebvre's variations*, a series proposed by Erwan Lefebvre: each variation plays an open problem of the platform at its first non-trivial size, so that it can be settled and then reused to attack the open problem itself.
-- source:
--   S. Ramanujan, Lost Notebook, as printed in G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part IV, Springer 2013, Entry 4.5.1 (book not read; cited from memory and via the platform parent). Proved for x >= 1 by E. A. Karatsuba, J. Comput. Appl. Math. 135 (2001) 225-240 (paper not read; the result is reported in the abstract of H. Alzer, On Ramanujan's double inequality for the gamma function, Bull. London Math. Soc. 35 (2003), page read, which states the two bounds with 1/100 and 1/30 hold for x >= 1). Checked independently with mpmath: theta_x = (Gamma(x+1)/(sqrt(pi)(x/e)^x))^6 - (8x^3+4x^2+x) lies strictly in (1/100, 1/30) on a grid of step 0.01 over [1, 1001] and on a log grid up to 10^40 (theta_1 = e^6/pi^3 - 13 = 0.0111976; 1/30 - theta_x ~ 11/(240 x) for large x).

import Mathlib

set_option autoImplicit false

namespace LefebvreVariations

theorem ramanujan_gamma_lower_bound (x : ℝ) (hx : 1 ≤ x) :
    Real.sqrt Real.pi * (x / Real.exp 1) ^ x *
        (8 * x ^ (3 : ℕ) + 4 * x ^ (2 : ℕ) + x + 1 / 100) ^ ((1 : ℝ) / 6) <
      Real.Gamma (x + 1) := by
  sorry

end LefebvreVariations

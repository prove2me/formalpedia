-- Prove2me | Theorems.hex_c5.hex_6f.Thm_LefebvreVariations_ramanujan_cosine_series_modulus_six
-- name    : LefebvreVariations.ramanujan_cosine_series_modulus_six
-- status  : Proved
-- author  : @Secousses
-- created : 2026-11-27T07:49:49.215533+00:00
-- url     : https://prove2.me/theorems/c56f45d3-5cdb-40e7-b3a4-1fe437571eb8
-- title:
--   Lefebvre's variations, No. 342 — on a theme by Ramanujan: a cosine Dirichlet series with quadratic phase of modulus 6 equals a finite trigonometric sum
-- statement:
--   The absolutely convergent series
--   $$
--   \sum_{n=1}^{\infty}\frac{\cos(\pi n^{2}/6)}{n^{2}}
--   =\frac{\pi^{2}}{6}-\frac{\pi^{2}}{\sqrt{6}}\sum_{r=1}^{6}\frac{r}{6}\Bigl(1-\frac{r}{6}\Bigr)\sin\Bigl(\frac{\pi}{4}+\frac{\pi r^{2}}{6}\Bigr).
--   $$
--
--   This is the case $a=6$ of an evaluation found on page 196 of Ramanujan's lost notebook, which is asserted for every even positive integer $a$ (for $a=2$ it reduces to Euler's evaluation of $\sum 1/n^2$). The left side is a Dirichlet series with a quadratic phase, the right side a finite trigonometric sum.
--
--   **Formalization Note** The series is given by `HasSum` over `n : ℕ` with the shift `n + 1`; the finite sum runs over `Finset.Icc (1 : ℕ) 6` and all quotients are taken in the reals.
--
--   **Why this is a variation.** Variation on RamanujanLostNotebook.PartIV.entry_10_3_1_a (Open on the platform; proved by Berndt-Chan-Tanigawa in the literature), Ramanujan's evaluation of sum cos(pi n^2/a)/n^2 for every even positive integer a. Here a is fixed to 6, a parameter case of the parent, which stays open for other even a. Truth rests on my 60-digit check via Hurwitz zeta of the exact identity; the parent has the same shape.
--
--   **Attribution.** This statement belongs to *Lefebvre's variations*, a series proposed by Erwan Lefebvre: each variation plays an open problem of the platform at its first non-trivial size, so that it can be settled and then reused to attack the open problem itself.
-- source:
--   B. C. Berndt, H. H. Chan and Y. Tanigawa, Two Dirichlet series evaluations found on page 196 of Ramanujan's Lost Notebook, Math. Proc. Cambridge Philos. Soc. (2012), DOI 10.1017/S0305004112000151 (existence and subject confirmed from the journal page; the theorems were not read). Also G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part IV, Springer 2013, Chapter 10 (not read, cited from memory). Truth established independently: the series is periodic in n mod 6 in its phase, so it equals sum_r cos(pi r^2/6) 6^-2 zeta(2, r/6) (Hurwitz zeta); mpmath at 60 digits matches the stated closed form to 1e-60 for a = 6 (also a = 2, 8).

import Mathlib

set_option autoImplicit false

namespace LefebvreVariations

theorem ramanujan_cosine_series_modulus_six :
    HasSum (fun n : ℕ => Real.cos (Real.pi * ((n : ℝ) + 1) ^ 2 / 6) / ((n : ℝ) + 1) ^ 2)
      (Real.pi ^ 2 / 6
        - Real.pi ^ 2 / Real.sqrt 6
          * ∑ r ∈ Finset.Icc (1 : ℕ) 6,
              (r : ℝ) / 6 * (1 - (r : ℝ) / 6)
                * Real.sin (Real.pi / 4 + Real.pi * (r : ℝ) ^ 2 / 6)) := by
  sorry

end LefebvreVariations

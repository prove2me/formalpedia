-- Prove2me | Theorems.hex_69.hex_48.Thm_APSCounting893_Main_field_separating_bad_polynomial
-- name    : APSCounting893.Main.field_separating_bad_polynomial
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T00:39:23.875555+00:00
-- url     : https://prove2.me/theorems/694883e6-3351-5a61-b7b3-cf177c5a7137
-- title:
--   A quantitative separating-form polynomial over arbitrary fields
-- statement:
--   Let $K$ be any field and $S\subset K^n$ a finite set. There is a nonzero polynomial $q$ in the coefficients of a linear form, of total degree at most $|S|^2$, such that $q(\lambda)\ne0$ implies that $\ell_\lambda(y)=\sum_i\lambda_iy_i$ is injective on $S$. For any finite nonempty $B\subset K$, independent uniform coefficients from $B$ satisfy
--   $$
--   \Pr[\ell_\lambda\text{ is not injective on }S]\le\frac{|S|^2}{|B|}.
--   $$
--   The excluded hyperplanes are exactly of the form $\ell_\lambda(y-z)=0$ for distinct points of $S$. Applied to the actual zero fiber together with the origin, this quantifies the separating-form choice in Section 5 and is valid in finite characteristic.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, separating linear form and finitely many excluded proper hyperplanes in Section 5, printed pp. 20–21, together with the Schwartz–Zippel parameter argument of Section 6.2, printed pp. 24–25, and Remark 6.7, printed p. 27. The displayed probability is the degree bound for the product of the stated hyperplane equations. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_bb.hex_88.Def_APSCounting893_Main_FieldLineGeometry
set_option autoImplicit false
open APSCounting893.Main MvPolynomial Classical

theorem APSCounting893.Main.field_separating_bad_polynomial
    (K : Type) [Field K] (n : ℕ) (S : Finset (Affine K n)) :
    ∃ q : Polynomials K n, q ≠ 0 ∧ q.totalDegree ≤ S.card^2 ∧
      (∀ lam, eval lam q ≠ 0 →
        Set.InjOn (fun y : Affine K n => ∑ j, lam j * y j) (S : Set _)) ∧
      (∀ B : Finset K, B.Nonempty →
        ((Fintype.piFinset fun _ : Fin n => B).filter
          (fun lam => ¬ Set.InjOn (fun y : Affine K n => ∑ j, lam j * y j)
            (S : Set _))).card / ((B.card : ℚ≥0)^n) ≤ (S.card^2 : ℚ≥0) / B.card) := by sorry

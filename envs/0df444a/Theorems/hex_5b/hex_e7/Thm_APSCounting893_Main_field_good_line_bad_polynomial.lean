-- Prove2me | Theorems.hex_5b.hex_e7.Thm_APSCounting893_Main_field_good_line_bad_polynomial
-- name    : APSCounting893.Main.field_good_line_bad_polynomial
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T00:50:06.296966+00:00
-- url     : https://prove2.me/theorems/5be734d7-5480-59d4-8232-544aefdfd3fb
-- title:
--   A quantitative good-line sampling polynomial in every characteristic
-- statement:
--   Let $K$ be algebraically closed in arbitrary characteristic, let $F:K^n\to K^{n+1}$ be a reduced map of degree at most $d$, and fix a finite shear normalization $\pi_c$ of its actual image closure $Y$. There are a nonempty relative open subset $U\subset Y$ over which $F$ is finite and surjective, and a nonzero polynomial $q$ in line-direction coefficients, such that
--   $$
--   \deg q\le nd^n+1,\qquad
--   q(\alpha)\ne0\Longrightarrow
--   \alpha\ne0\ \text{and}\
--   \overline{0\alpha}\cap\bigl(\pi_c(Y\setminus U)\bigr)^{\mathrm c}\ne\varnothing.
--   $$
--   Here $\overline{0\alpha}$ denotes the affine line through zero in direction $\alpha$. For independent uniform coefficients of $\alpha$ from any finite nonempty $B\subset K$, the probability that either conclusion fails is at most
--   $$
--   \frac{nd^n+1}{|B|}.
--   $$
--   This gives the good-line hypotheses of Proposition 4.2 with an explicit finite-grid bound. It uses the normalized Perron leading-coefficient product and remains valid without separability.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Perron leading-coefficient product and finite open family in Proposition 4.1, printed p. 16, good-line choice in Proposition 4.2, printed p. 17, finite-grid parameter argument in Section 6.2, printed pp. 24–25, and Remark 6.7, printed p. 27. The displayed bound follows by multiplying the stated Perron product of degree at most nd^n by one direction coordinate. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_bb.hex_88.Def_APSCounting893_Main_FieldLineGeometry
set_option autoImplicit false
open APSCounting893.Main MvPolynomial Classical

theorem APSCounting893.Main.field_good_line_bad_polynomial
    (K : Type) [Field K] [IsAlgClosed K]
    (F : FieldGeometry.ReducedMap K) (c : Affine K F.n)
    (hc : FieldGeometry.IsNormalization (imageClosure F.F) c) :
    ∃ (U : Set (Affine K (F.n+1))) (q : Polynomials K F.n),
      FieldGeometry.GoodOpen F U ∧
      q ≠ 0 ∧ q.totalDegree ≤ F.n * F.d^F.n + 1 ∧
      (∀ alpha, eval alpha q ≠ 0 → alpha ≠ 0 ∧
        (affineLine 0 alpha ∩ FieldGeometry.normalizationOpen F c U).Nonempty) ∧
      (∀ B : Finset K, B.Nonempty →
        ((Fintype.piFinset fun _ : Fin F.n => B).filter
          (fun alpha => ¬ (alpha ≠ 0 ∧
            (affineLine 0 alpha ∩ FieldGeometry.normalizationOpen F c U).Nonempty))).card /
              ((B.card : ℚ≥0)^F.n) ≤ (F.n * F.d^F.n + 1 : ℚ≥0) / B.card) := by sorry

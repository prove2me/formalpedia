-- Prove2me | Theorems.hex_4a.hex_48.Thm_APSCounting893_Main_aps_dimension_boundary_cases
-- name    : APSCounting893.Main.aps_dimension_boundary_cases
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T10:20:52.75856+00:00
-- url     : https://prove2.me/theorems/4a486a5e-4da5-44ca-a597-062500d4413e
-- title:
--   The zero-dimensional and full-dimensional APS cases
-- statement:
--   Let $F:\mathbb C^n\to\mathbb C^{m+1}$ be a polynomial map and let $Y$ be its Zariski image closure. The two boundary dimension cases satisfy:
--   1. If $\dim Y=0$, all outputs are constant polynomials, and
--   $$
--   \operatorname{APS}(F)\iff f_i(0)=0\quad\text{for every }i.
--   $$
--   2. If $\dim Y=m+1$, then
--   $$
--   \operatorname{APS}(F).
--   $$
--   These are the boundary cases removed before applying the input reduction in the proof of Theorem 1.3. The statements include arbitrary constant outputs and allow zero input arity.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Section 3.3 opening discussion and proof of Theorem 1.3, printed pp. 14 and 26, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_46.hex_5a.Def_APSCounting893_Main_Geometry
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.aps_dimension_boundary_cases {n m : ℕ}
    (F : PolynomialMap ℂ n (m+1)) :
    (RSCapacity.algDim (imageClosure F)=0 →
      (hasAPS F ↔ ∀ i, MvPolynomial.eval (0 : Affine ℂ n) (F i)=0)) ∧
    (RSCapacity.algDim (imageClosure F)=(((m+1 : ℕ) : ℕ∞) : WithBot ℕ∞) →
      hasAPS F) := by sorry

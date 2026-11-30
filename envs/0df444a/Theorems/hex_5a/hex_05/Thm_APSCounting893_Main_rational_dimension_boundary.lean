-- Prove2me | Theorems.hex_5a.hex_05.Thm_APSCounting893_Main_rational_dimension_boundary
-- name    : APSCounting893.Main.rational_dimension_boundary
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T14:38:44.320204+00:00
-- url     : https://prove2.me/theorems/5a05a359-eb69-580d-a127-8fa98cf38a66
-- title:
--   Rational circuit APS at zero and full image dimension
-- statement:
--   Let $C$ be a rational arithmetic circuit with $n$ input variables and $m$ ordered outputs, and let $F$ denote its represented polynomial map. No additional validity hypothesis is required for the statement about the total polynomial semantics. Write $Y$ for the Zariski closure of its image over $\mathbb C$.
--
--   The two boundary cases of the image-dimension reduction are
--   $$
--   \dim Y=0\ \Longrightarrow\
--   \bigl(\operatorname{APS}(F)\iff \forall i,\ [X^0]f_i=0\bigr),
--   $$
--   and
--   $$
--   \dim Y=m\ \Longrightarrow\ \operatorname{APS}(F).
--   $$
--   Here APS uses the actual algebraic closure of the rational coefficient field. Both conclusions include the empty-output case $m=0$. These cases reduce the remaining rational circuit algorithm to strictly intermediate image dimension.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Section 6 and proof of Theorem 1.3, printed pp. 25–27 (boundary cases r=0 and r=m). https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_9d.hex_93.Def_APSCounting893_Main_SampledResultant
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.rational_dimension_boundary {n : ℕ} (C : ArithmeticCircuit n) :
    (RSCapacity.algDim (imageClosure (rationalComplexPolynomials C))=0 →
      (PolynomialAPS .rational (circuitPolynomials .rational C) ↔
        ∀ o,(circuitPolynomials .rational C o).coeff 0=0)) ∧
    (RSCapacity.algDim (imageClosure (rationalComplexPolynomials C))=
      ((C.outputs.length : ℕ∞) : WithBot ℕ∞) →
      PolynomialAPS .rational (circuitPolynomials .rational C)) := by sorry

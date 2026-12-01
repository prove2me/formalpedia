-- Prove2me | Theorems.hex_69.hex_91.Thm_APSCounting893_Main_generic_output_function_field_dimension
-- name    : APSCounting893.Main.generic_output_function_field_dimension
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T18:53:53.191978+00:00
-- url     : https://prove2.me/theorems/69913dad-99cd-5bdf-9d9d-10fcc392b2ba
-- title:
--   The characteristic-free output function-field dimension equation
-- statement:
--   Let $k$ be any field and let $F=(f_1,\ldots,f_m)$ be polynomials in $n$ variables over $k$. Inside the actual rational function field $E=k(x_1,\ldots,x_n)$, form the intermediate field $L=k(f_1,\ldots,f_m)$. Then
--   $$
--   \operatorname{trdeg}_k L+\operatorname{trdeg}_L E=n.
--   $$
--   Both transcendence degrees are finite. This is the function-field dimension equation behind the positive-characteristic generic-fiber method in Remark 6.7: the relative transcendence degree recovers the image transcendence degree by subtraction from the number of input variables. No Jacobian rank or separability hypothesis is used. The assertion concerns the actual generated intermediate field and does not by itself assert the algorithmic dimension-computation bound.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Remark 6.7, printed p. 27, first bullet: generic-fiber dimension is subtracted from n in arbitrary characteristic. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. This theorem isolates the underlying function-field transcendence-degree equation; the additive tower formula is Stacks Project Tag 030H, https://stacks.math.columbia.edu/tag/030H.

import Mathlib
set_option autoImplicit false
namespace APSCounting893.Main
end APSCounting893.Main

theorem APSCounting893.Main.generic_output_function_field_dimension (K : Type) [Field K] (n m : ℕ)
    (F : Fin m → MvPolynomial (Fin n) K) :
    let E := FractionRing (MvPolynomial (Fin n) K)
    let L := IntermediateField.adjoin K
      (Set.range (fun i => algebraMap (MvPolynomial (Fin n) K) E (F i)))
    (Algebra.trdeg K L).toNat+(Algebra.trdeg L E).toNat=n := by sorry

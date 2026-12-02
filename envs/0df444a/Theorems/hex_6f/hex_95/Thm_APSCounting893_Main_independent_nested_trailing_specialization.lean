-- Prove2me | Theorems.hex_6f.hex_95.Thm_APSCounting893_Main_independent_nested_trailing_specialization
-- name    : APSCounting893.Main.independent_nested_trailing_specialization
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-02T07:46:15.793379+00:00
-- url     : https://prove2.me/theorems/6f95aeef-74af-5350-992e-36ac8f67df07
-- title:
--   Independent parameter specialization preserves every nested trailing coefficient
-- statement:
--   Let $k\subseteq K$ be a field extension in arbitrary characteristic, and let $\theta_1,\ldots,\theta_s\in K$ be algebraically independent over $k$. Let $R\ne0$ be a polynomial over $k$ in the parameter variables and $q+1$ auxiliary variables. For every finite ordered list of auxiliary variables,
--   $$
--   (\operatorname{TC}_{i_r}\cdots\operatorname{TC}_{i_1}R)(\theta)
--   =\operatorname{TC}_{i_r}\cdots\operatorname{TC}_{i_1}(R(\theta)).
--   $$
--   This gives the generic specialization step in the source's symbolic resultant construction. The base field can be finite: algebraic independence makes the substitution into the auxiliary polynomial ring injective, so no nonzero trailing coefficient disappears.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Section 6.2, symbolic indeterminate argument preceding equation (6.2), printed p. 24; characteristic extension in Remark 6.7, printed p. 27. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_0e.hex_67.Def_APSCounting893_Main_CoefficientLanguages
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.independent_nested_trailing_specialization
    (k K : Type) [Field k] [Field K] [Algebra k K] {s q : ℕ}
    (theta : Fin s → K) (hTheta : AlgebraicIndependent k theta)
    (order : List (Fin (q+1)))
    (R : MvPolynomial (Fin (s+(q+1))) k) (hR : R ≠ 0) :
    (MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap k K))
      (Fin.addCases (fun i => MvPolynomial.C (theta i)) MvPolynomial.X))
      (nestedTrailing (order.map (Fin.natAdd s)) R) =
      nestedTrailing order ((MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap k K))
      (Fin.addCases (fun i => MvPolynomial.C (theta i)) MvPolynomial.X)) R) := by sorry

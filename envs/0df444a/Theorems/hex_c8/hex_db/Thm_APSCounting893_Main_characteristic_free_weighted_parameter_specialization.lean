-- Prove2me | Theorems.hex_c8.hex_db.Thm_APSCounting893_Main_characteristic_free_weighted_parameter_specialization
-- name    : APSCounting893.Main.characteristic_free_weighted_parameter_specialization
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T17:54:51.913683+00:00
-- url     : https://prove2.me/theorems/c8db9beb-8753-5d4c-9b5d-e4145b7b246a
-- title:
--   Weighted algebraic-parameter APS specialization in arbitrary characteristic
-- statement:
--   Let K be an algebraically closed field of arbitrary characteristic, let $F:K^n\to K^m$ have output degrees at most D, let $g\in K[T]$ have positive degree d, and fix an input coordinate j. Define
--   $$
--   G(Y)=\left(F(Y),\ g(Y_j),\ (g(Y_j)Y_i^{dD})_{i=1}^n\right).
--   $$
--   For $\beta\in K$, let $F_{j,\beta}$ denote substitution of beta for the j-th input coordinate, retaining the original coordinate labels. Then
--   $$
--   0\in\overline{G(K^n)}
--   \iff
--   \exists\beta\in K,\quad g(\beta)=0
--   \ \text{and}\
--   0\in\overline{F_{j,\beta}(K^n)}.
--   $$
--   All closures are actual Zariski image closures. The polynomial g need not be monic or squarefree, and no input coordinate is required to have nonnegative valuation.
--
--   This is the characteristic-unrestricted geometric correctness assertion for weighted coefficient-field lifting. The pole-control outputs preserve the approximation problem when an approximate algebraic parameter is replaced by an exact root. The theorem imposes no separability or finite Puiseux ramification condition and asserts no machine running-time bound.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Remark 6.7, printed p. 27, coefficient-field extensions and arbitrary-characteristic residue interpretation; Theorem 3.11, printed p. 13, approximate vanishing and image closure; Proposition 4.5, printed p. 18, monic integrality and residue specialization. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. The weighted system is a derived implementation lemma for coefficient lifting, extending the already proved weighted_parameter_specialization to every algebraically closed field. Its pole-control argument is proved explicitly; no separability or finite ramification is assumed.

import Definitions.hex_c5.hex_8f.Def_APSCounting893_Main_WeightedParameterSystem
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.characteristic_free_weighted_parameter_specialization
    (K : Type) [Field K] [IsAlgClosed K] {n m : ℕ}
    (F : PolynomialMap K n m) (g : Polynomial K) (j : Fin n) (D : ℕ)
    (hDegreeG : 0<g.natDegree) (hDegree : ∀ k,(F k).totalDegree≤D) :
    ((0 : Affine K (m+(1+n)))∈imageClosure (weightedParameterSystem F g j D)) ↔
      ∃ β : K,g.eval β=0 ∧
        (0 : Affine K m)∈imageClosure (specializeParameterMap F j β) := by sorry

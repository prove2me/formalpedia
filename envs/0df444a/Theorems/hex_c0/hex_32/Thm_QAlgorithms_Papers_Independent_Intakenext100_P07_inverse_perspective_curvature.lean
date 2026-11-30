-- Prove2me | Theorems.hex_c0.hex_32.Thm_QAlgorithms_Papers_Independent_Intakenext100_P07_inverse_perspective_curvature
-- name    : QAlgorithms.Papers.Independent.Intakenext100.P07.inverse_perspective_curvature
-- status  : Open
-- author  : @Gohan
-- created : 2026-10-31T04:34:49.17783+00:00
-- url     : https://prove2.me/theorems/c03227fd-5bbf-40fb-9901-398ff90e243a
-- title:
--   A.2
-- statement:
--   All quantum systems below are finite-dimensional complex Hilbert spaces of positive dimension, and logarithms are binary. A normalized state is positive semidefinite with trace one; a subnormalized state has trace at most one. Marginals are partial traces. All matrix arguments A,B (and the corresponding second pair in convex combinations) are positive definite; X is an arbitrary rectangular linear map, and convexity is in Loewner order.
--
--   On positive definite matrix pairs, BA^{-1}B is jointly operator convex and (A^{-1}+B^{-1})^{-1} is jointly operator concave.
--
--   $$
--   (A,B)\mapsto BA^{-1}B\text{ is jointly convex};\qquad(A,B)\mapsto(A^{-1}+B^{-1})^{-1}\text{ is jointly concave}.
--   $$
--
--   This result records the source’s operational or structural relation, with the stated endpoint and attainment clauses retained.
-- source:
--   Quantum Information Processing with Finite Resources -- Mathematical Foundations, arXiv:1504.00233v5, PDF p. 125, A.2

import Definitions.hex_a9.hex_94.Def_QAlgorithms_Papers_Independent_Intakenext100_P07

noncomputable section

open Filter

open scoped BigOperators Matrix ComplexConjugate ComplexOrder Matrix.Norms.L2Operator Topology

namespace QAlgorithms.Papers.Independent.Intakenext100.P07

attribute [local instance] Classical.propDecidable Classical.decEq

variable {I J A B C D X Y Z : Type*}

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

variable [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

variable [Fintype Z] [DecidableEq Z]

/-- NODE paper:1504.00233#A.2
A.2, arXiv:1504.00233v5, PDF p.125. -/
theorem inverse_perspective_curvature [Nonempty I] (M N R S : paperMat I) (hM : M.PosDef) (hN : N.PosDef)
    (hR : R.PosDef) (hS : S.PosDef) (l : ℝ) (hl : l ∈ Set.Icc 0 1) :
    paperBelow (paperMix l N S*(paperMix l M R)⁻¹*paperMix l N S) (paperMix l (N*M⁻¹*N) (S*R⁻¹*S)) ∧
    paperBelow (paperMix l ((M⁻¹+N⁻¹)⁻¹) ((R⁻¹+S⁻¹)⁻¹)) (((paperMix l M R)⁻¹+(paperMix l N S)⁻¹)⁻¹) := by sorry

end QAlgorithms.Papers.Independent.Intakenext100.P07

end

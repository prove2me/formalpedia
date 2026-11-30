-- Prove2me | Theorems.hex_c0.hex_9c.Thm_QAlgorithms_Papers_Independent_Intakenext100_P07_helstrom
-- name    : QAlgorithms.Papers.Independent.Intakenext100.P07.helstrom
-- status  : Open
-- author  : @Gohan
-- created : 2026-10-31T04:41:42.988648+00:00
-- url     : https://prove2.me/theorems/c09c0eef-e707-4122-be9f-e8d1c14c13b7
-- title:
--   §3.2 (3.25): optimal equal-prior discrimination
-- statement:
--   All quantum systems below are finite-dimensional complex Hilbert spaces of positive dimension, and logarithms are binary. A normalized state is positive semidefinite with trace one; a subnormalized state has trace at most one. Marginals are partial traces. Here $F$ is squared algebraic fidelity, $F_*$ is squared generalized fidelity, $P=\sqrt{1-F_*}$ is purified distance, and $\Delta(\rho,\tau)=\max_{0\le M\le I}|\operatorname{Tr}((\rho-\tau)M)|$.
--
--   For normalized ρ,τ, max_{effects M} (TrρM+Trτ(I−M))/2=(1+Δ(ρ,τ))/2, attained by a spectral projector.
--
--   $$
--   \max_{0\le M\le I}\frac{\operatorname{Tr}(\rho M)+\operatorname{Tr}(\tau(I-M))}2=\frac{1+\Delta(\rho,\tau)}2.
--   $$
--
--   This result records the source’s operational or structural relation, with the stated endpoint and attainment clauses retained.
-- source:
--   Quantum Information Processing with Finite Resources -- Mathematical Foundations, arXiv:1504.00233v5, PDF p. 43, §3.2 (3.25): optimal equal-prior discrimination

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

/-- NODE paper:1504.00233#3.helstrom
§3.2 (3.25): optimal equal-prior discrimination, arXiv:1504.00233v5, PDF p.43. -/
theorem helstrom [Nonempty I] (r s : paperMat I) (hr : IsDensityMatrix r) (hs : IsDensityMatrix s) :
    (∃ M : paperMat I, IsEffect M ∧ ((r*M).trace.re+(s*(1-M)).trace.re)/2 = (1+paperDelta r s)/2) ∧
    ∀ M : paperMat I, IsEffect M → ((r*M).trace.re+(s*(1-M)).trace.re)/2 ≤ (1+paperDelta r s)/2 := by sorry

end QAlgorithms.Papers.Independent.Intakenext100.P07

end

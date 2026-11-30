-- Prove2me | Theorems.hex_da.hex_20.Thm_QAlgorithms_Papers_Independent_Intakenext100_P07_ball_properties
-- name    : QAlgorithms.Papers.Independent.Intakenext100.P07.ball_properties
-- status  : Open
-- author  : @Gohan
-- created : 2026-10-31T04:51:51.647934+00:00
-- url     : https://prove2.me/theorems/da20cf55-d8e3-4be3-976a-7847c0673bd7
-- title:
--   §6.2.1: compact convex smoothing balls
-- statement:
--   All quantum systems below are finite-dimensional complex Hilbert spaces of positive dimension, and logarithms are binary. A normalized state is positive semidefinite with trace one; a subnormalized state has trace at most one. Marginals are partial traces. Here $F$ is squared algebraic fidelity, $F_*$ is squared generalized fidelity, $P=\sqrt{1-F_*}$ is purified distance, and $\Delta(\rho,\tau)=\max_{0\le M\le I}|\operatorname{Tr}((\rho-\tau)M)|$. The symbols $H_{\min}$ and $H_{\max}$ denote conditional min- and max-entropy, with values $+\infty$ and $-\infty$ at zero. Smoothing optimizes over all subnormalized states in the purified-distance ball; every entropy radius satisfies $0\le\varepsilon<\sqrt{\operatorname{Tr}\rho}$.
--
--   For the source radius domain the subnormalized purified-distance ball is compact, convex, nested in ε, and B^0(ρ)={ρ}.
--
--   $$
--   \mathcal B^\varepsilon(\rho)\text{ is compact and convex},\qquad\varepsilon<\varepsilon^\prime\Longrightarrow\mathcal B^\varepsilon(\rho)\subseteq\mathcal B^{\varepsilon^\prime}(\rho),\quad\mathcal B^0(\rho)=\{\rho\}.
--   $$
--
--   This result records the source’s operational or structural relation, with the stated endpoint and attainment clauses retained.
-- source:
--   Quantum Information Processing with Finite Resources -- Mathematical Foundations, arXiv:1504.00233v5, PDF p. 98, §6.2.1: compact convex smoothing balls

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

/-- NODE paper:1504.00233#6.ballproperties
§6.2.1: compact convex smoothing balls, arXiv:1504.00233v5, PDF p.98. -/
theorem ball_properties [Nonempty I] (r : paperMat I) (hr : paperSubnormalized r) (e ep : ℝ)
    (he : Radius r e) (hep : Radius r ep) :
    IsCompact (paperBall r e) ∧ Convex ℝ (paperBall r e) ∧ (e < ep → paperBall r e ⊆ paperBall r ep) ∧ paperBall r 0 = {r} := by sorry

end QAlgorithms.Papers.Independent.Intakenext100.P07

end

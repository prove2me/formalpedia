-- Prove2me | Theorems.hex_92.hex_7f.Thm_PsdTracePairing_trace_mul_le_opNorm_mul_trace
-- name    : PsdTracePairing.trace_mul_le_opNorm_mul_trace
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-16T07:18:19.691325+00:00
-- url     : https://prove2.me/theorems/927f3e55-5704-51d5-85b8-8b8ac5a01167
-- title:
--   Trace pairing against a positive semidefinite factor is bounded by the operator norm
-- statement:
--   Let $F$ be a positive semidefinite complex matrix and $X$ an arbitrary square complex matrix
--   of the same size. Then
--   $$\operatorname{Re}\operatorname{tr}(FX) \;\le\; \|X\|_\infty \,\operatorname{tr}(F),$$
--   where $\|X\|_\infty$ is the $\ell^2$ operator norm. Note $\operatorname{tr}(F)$ is real and
--   nonnegative, so the right-hand side is the operator norm scaled by the total weight of $F$.
--
--   This is the standard Hölder-type pairing between the trace class and the operator norm,
--   specialised to the case where the trace-class factor is positive semidefinite.
-- source:
--   Extracted from a formalisation of Theorem IV.1 of Beigi-Koenig, arXiv:1101.1065 (the instantaneous-measurement bound), now in progress as QAlgorithms.Papers.Independent.Intake100.P57.instantaneous_identification_bound. Mathlib carries the L2 operator norm on matrices (scope Matrix.Norms.L2Operator) with the C*-identity, submultiplicativity and the mulVec bound, but neither of these facts. The usual proof needs the operator inequality X <= norm(X) I, i.e. the identification of the operator norm with the largest eigenvalue, which Mathlib does not carry for matrices; this is proved instead through the columns of the matrix square root.

import Mathlib

noncomputable section

open scoped Matrix ComplexConjugate ComplexOrder MatrixOrder

open scoped Matrix.Norms.L2Operator

namespace PsdTracePairing

/-- For positive semidefinite `F`, the trace pairing against any matrix is bounded by the
operator norm times the trace. -/
theorem trace_mul_le_opNorm_mul_trace {n : Type} [Fintype n] [DecidableEq n]
    (F X : Matrix n n ℂ) (hF : F.PosSemidef) :
    (F * X).trace.re ≤ ‖X‖ * F.trace.re := by sorry

end PsdTracePairing

end

-- Prove2me | Theorems.hex_78.hex_c3.Thm_JencovaRuskai_proposition_1
-- name    : JencovaRuskai.proposition_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:08:57.575502+00:00
-- url     : https://prove2.me/theorems/78c347e7-7f71-580f-b31d-14c23d6eaee8
-- title:
--   Proposition 1 (corrected: equality iff $U^*AU=B$): $J_p(U,A,B)\ge0$ for unitary $U$ and unit-trace $A,B$
-- statement:
--   Let $U$ be unitary and $A,B$ positive definite with $\operatorname{Tr}A=\operatorname{Tr}B=1$, and $p\in(0,2]$. Then $J_p(U,A,B)\ge0$, with equality if and only if $U^*AU=B$.
--
--   Differences from the source:
--   - correction: equality if and only if A = U*BU → equality if and only if U*AU = B; reason: the paper's own Eq. (13) gives J_p(U, A, B) = J_p(I, U*AU, B), which vanishes iff U*AU = B (by (14) and Klein's inequality). Counterexample to the printed form: d = 2, U = diag(1, i), B = [[1/2, 3/10], [3/10, 1/2]], A = U*BU = [[1/2, 3i/10], [−3i/10, 1/2]]; then U*AU has off-diagonal entries −3/10, so U*AU ≠ B and J_p(U, A, B) > 0 although A = U*BU
--   - reading: Proposition 1 with no range of p, J_p defined by (6)-(7) for p ∈ (0, 2] → every p ∈ (0, 2]; reason: J_p is defined for p ∈ (0, 2] (p. 5); "we will henceforth concentrate on p ∈ (0, 2)" (p. 7) concerns the equality theory
--   - encoding: M_d (and H_1, H_2, H_3) of dimension ≥ 1 → Matrix n n ℂ over a nonempty finite index type (`[Nonempty n]`); reason: n ≃ Fin d; the same matrices
--   - encoding: J_p(K, A, B) defined by Eq. (6) → Jp p K A B, the explicit form Eq. (7); reason: Eq. (7) is the paper's own evaluation of (6) on positive definite pairs, for p ∈ (0, 2]
--   - encoding: traces of products such as Tr K*A^pKB^{1−p}, Tr KK*A log A (real numbers) → the real part of Matrix.trace; reason: on the stated domain these traces are real, so taking the real part changes no value
--   - encoding: A^p, log A, B^{−1}, A^{it} of positive definite matrices by the spectral theorem → mpow, mlog, ginv, ipow: the continuous functional calculus cfc of Hermitian matrices; reason: on positive definite matrices cfc is the spectral-theorem matrix function used by the paper
-- source:
--   Jenčová, Ruskai, A Unified Treatment of Convexity of Relative Entropy and Related Trace Functions, with Conditions for Equality, arXiv:0903.2895v4, Proposition 1, p. 6

import Mathlib
import Definitions.hex_12.hex_66.Def_JencovaRuskai_Jp

set_option autoImplicit false

open Matrix
open scoped ComplexOrder Kronecker

namespace JencovaRuskai

/-- arXiv:0903.2895v4, Proposition 1, p. 6 (PDF 31), corrected equality case. For `U` unitary,
`A, B` positive definite with `Tr A = Tr B = 1` and `p ∈ (0, 2]`: `J_p(U, A, B) ≥ 0`, with equality
if and only if `U* A U = B` (the paper prints `A = U* B U`, which contradicts its own Eq. (13),
`J_p(U, A, B) = J_p(I, U*AU, B)`). -/
theorem proposition_1 {n : Type} [Fintype n] [DecidableEq n] [Nonempty n] (U : Matrix n n ℂ)
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (A B : Matrix n n ℂ) (hA : A.PosDef) (hB : B.PosDef)
    (hTrA : Matrix.trace A = 1) (hTrB : Matrix.trace B = 1) (p : ℝ) (hp0 : 0 < p) (hp2 : p ≤ 2) :
    0 ≤ Jp p U A B ∧ (Jp p U A B = 0 ↔ Uᴴ * A * U = B) := by sorry

end JencovaRuskai

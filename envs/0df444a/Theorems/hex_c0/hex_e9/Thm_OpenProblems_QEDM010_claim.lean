-- Prove2me | Theorems.hex_c0.hex_e9.Thm_OpenProblems_QEDM010_claim
-- name    : OpenProblems.QEDM010.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T08:17:00.171062+00:00
-- url     : https://prove2.me/theorems/c0e94a90-6f4e-5cf2-bf4d-a89323794e9e
-- title:
--   Jacobi matrix of primes
-- statement:
--   Let $J$ be the self-adjoint Jacobi operator on $\ell^2(\mathbb N)$ given by $(Ju)_n=p_{n-1}u_{n-1}+p_nu_{n+1}$ (with $p_0u_0:=0$), where $p_n$ is the $n$-th prime. It is self-adjoint by Carleman's criterion, since $\sum1/p_n=\infty$. Decide whether $\sigma(J)=\sigma_{ac}(J)=\mathbb R$ with no singular part.
-- source:
--   QED open problem QED-M010, https://floration.github.io/QED/#QED-M010

import Mathlib
import Definitions.hex_f7.hex_3a.Def_QED_M010

namespace OpenProblems.QEDM010
theorem claim : Claim := by sorry
end OpenProblems.QEDM010

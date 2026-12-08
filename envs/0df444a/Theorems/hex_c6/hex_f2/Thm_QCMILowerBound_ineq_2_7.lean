-- Prove2me | Theorems.hex_c6.hex_f2.Thm_QCMILowerBound_ineq_2_7
-- name    : QCMILowerBound.ineq_2_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:28:10.303995+00:00
-- url     : https://prove2.me/theorems/c6f2ad97-9cef-5de5-b9ec-da4ae4f4a482
-- title:
--   Inequality (2.7) — $\|\sqrt M-\sqrt N\|_2^2\le\|M-N\|_1\le\|\sqrt M-\sqrt N\|_2\|\sqrt M+\sqrt N\|_2$
-- statement:
--   For all positive semidefinite complex matrices $M,N$ of the same finite size,
--   $$\big\|\sqrt M-\sqrt N\big\|_2^2\ \le\ \|M-N\|_1\ \le\ \big\|\sqrt M-\sqrt N\big\|_2\,\big\|\sqrt M+\sqrt N\big\|_2,\qquad(2.7)$$
--   where $\|\cdot\|_2$ is the Hilbert–Schmidt norm and $\|\cdot\|_1$ the trace norm. Both inequalities are stated.
--
--   Differences from the source:
--   - encoding: operators on a finite-dimensional complex Hilbert space H (p. 1) → complex matrices indexed by a finite type n : Type; reason: every finite-dimensional space is ℂ^d for a finite type
--   - reading: 'positive matrices M, N' (the setting of (2.5), p. 6) → M, N positive semidefinite; reason: 'positive' in the matrix-analysis sense of Audenaert's inequality (2.5), which the proof applies
--   - encoding: ‖·‖₂ Hilbert-Schmidt norm, ‖·‖₁ trace norm → published MomentPolytopes.QuantumFunctionals.frobNorm X = √(Σ|X_ij|²) and WildeQIT.traceNorm X = Re Tr √(X†X); reason: the same norms; the trace of √(X†X) is real, so the real part changes no instance
-- source:
--   L. Zhang, J. Wu, A lower bound of quantum conditional mutual information, arXiv:1403.1424v2, Inequality (2.7), p. 6

import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_6a.hex_d0.Def_MomentPolytopes_QuantumFunctionals_Spectra
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Definitions.hex_96.hex_8e.Def_QCMILowerBound_CMI

open scoped Matrix ComplexOrder

namespace QCMILowerBound

/-- L. Zhang, J. Wu, arXiv:1403.1424v2, Inequality (2.7) (p. 6). For all positive semidefinite
complex matrices `M`, `N` of the same finite size,
`‖√M − √N‖₂² ≤ ‖M − N‖₁ ≤ ‖√M − √N‖₂ ‖√M + √N‖₂`,
with `‖·‖₂` the Hilbert-Schmidt (Frobenius) norm and `‖·‖₁` the trace norm. -/
theorem ineq_2_7 {n : Type} [Fintype n] [DecidableEq n]
    (M N : Matrix n n ℂ) (hM : M.PosSemidef) (hN : N.PosSemidef) :
    MomentPolytopes.QuantumFunctionals.frobNorm (msqrt M - msqrt N) ^ 2 ≤
        WildeQIT.traceNorm (M - N) ∧
      WildeQIT.traceNorm (M - N) ≤
        MomentPolytopes.QuantumFunctionals.frobNorm (msqrt M - msqrt N) *
          MomentPolytopes.QuantumFunctionals.frobNorm (msqrt M + msqrt N) := by sorry

end QCMILowerBound

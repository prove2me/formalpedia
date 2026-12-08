-- Prove2me | Theorems.hex_b0.hex_24.Thm_QCMILowerBound_ineq_2_8
-- name    : QCMILowerBound.ineq_2_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:28:09.45597+00:00
-- url     : https://prove2.me/theorems/b0248b14-b982-525f-afaf-c92c1092e3d4
-- title:
--   Inequality (2.8) — $\frac{\|\rho-\sigma\|_1^2}{\|\sqrt\rho+\sqrt\sigma\|_2^2}\le\|\sqrt\rho-\sqrt\sigma\|_2^2\le\|\rho-\sigma\|_1$ and $\|\sqrt\rho+\sqrt\sigma\|_2\in[\sqrt2,2]$
-- statement:
--   For all density matrices $\rho,\sigma$ of the same finite size:
--
--   1. $\dfrac{1}{\|\sqrt\rho+\sqrt\sigma\|_2^2}\,\|\rho-\sigma\|_1^2\le\|\sqrt\rho-\sqrt\sigma\|_2^2\le\|\rho-\sigma\|_1$; (2.8)
--   2. $\sqrt2\le\|\sqrt\rho+\sqrt\sigma\|_2\le2$;
--   3. $\frac14\le\dfrac{1}{\|\sqrt\rho+\sqrt\sigma\|_2^2}\le\frac12$.
--
--   $\|\cdot\|_2$ is the Hilbert–Schmidt norm, $\|\cdot\|_1$ the trace norm.
--
--   Differences from the source:
--   - encoding: operators on a finite-dimensional complex Hilbert space H (p. 1) → complex matrices indexed by a finite type n : Type; reason: every finite-dimensional space is ℂ^d for a finite type
--   - encoding: ‖·‖₂ Hilbert-Schmidt norm, ‖·‖₁ trace norm → published MomentPolytopes.QuantumFunctionals.frobNorm X = √(Σ|X_ij|²) and WildeQIT.traceNorm X = Re Tr √(X†X); reason: the same norms; the trace of √(X†X) is real, so the real part changes no instance
-- source:
--   L. Zhang, J. Wu, A lower bound of quantum conditional mutual information, arXiv:1403.1424v2, Inequality (2.8), p. 6

import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_6a.hex_d0.Def_MomentPolytopes_QuantumFunctionals_Spectra
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Definitions.hex_96.hex_8e.Def_QCMILowerBound_CMI

open scoped Matrix ComplexOrder

namespace QCMILowerBound

/-- L. Zhang, J. Wu, arXiv:1403.1424v2, Inequality (2.8) and the range statement after it (p. 6).
For all density matrices `ρ`, `σ` of the same finite size:
(a) `‖ρ − σ‖₁² / ‖√ρ + √σ‖₂² ≤ ‖√ρ − √σ‖₂² ≤ ‖ρ − σ‖₁`;
(b) `√2 ≤ ‖√ρ + √σ‖₂ ≤ 2`;
(c) `1/4 ≤ 1 / ‖√ρ + √σ‖₂² ≤ 1/2`.
`‖·‖₂` is the Hilbert-Schmidt (Frobenius) norm, `‖·‖₁` the trace norm. -/
theorem ineq_2_8 {n : Type} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ)
    (hσ : QAlgorithms.IsDensityMatrix σ) :
    (WildeQIT.traceNorm (ρ - σ) ^ 2 /
          MomentPolytopes.QuantumFunctionals.frobNorm (msqrt ρ + msqrt σ) ^ 2 ≤
        MomentPolytopes.QuantumFunctionals.frobNorm (msqrt ρ - msqrt σ) ^ 2 ∧
      MomentPolytopes.QuantumFunctionals.frobNorm (msqrt ρ - msqrt σ) ^ 2 ≤
        WildeQIT.traceNorm (ρ - σ)) ∧
    (Real.sqrt 2 ≤ MomentPolytopes.QuantumFunctionals.frobNorm (msqrt ρ + msqrt σ) ∧
      MomentPolytopes.QuantumFunctionals.frobNorm (msqrt ρ + msqrt σ) ≤ 2) ∧
    ((1 : ℝ) / 4 ≤ 1 / MomentPolytopes.QuantumFunctionals.frobNorm (msqrt ρ + msqrt σ) ^ 2 ∧
      1 / MomentPolytopes.QuantumFunctionals.frobNorm (msqrt ρ + msqrt σ) ^ 2 ≤ (1 : ℝ) / 2) := by sorry

end QCMILowerBound

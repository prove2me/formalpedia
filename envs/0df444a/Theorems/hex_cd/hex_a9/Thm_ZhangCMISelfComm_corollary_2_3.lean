-- Prove2me | Theorems.hex_cd.hex_a9.Thm_ZhangCMISelfComm_corollary_2_3
-- name    : ZhangCMISelfComm.corollary_2_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:27:34.831578+00:00
-- url     : https://prove2.me/theorems/cda93d9b-d0ef-5f26-b540-85ad6472f7ec
-- title:
--   Corollary 2.3 — $I(A:C|B)_\rho=0$ implies $[M,M^\dagger]=0$
-- statement:
--   For every density matrix $\rho_{ABC}$ on $\mathcal H_A\otimes\mathcal H_B\otimes\mathcal H_C$ (finite-dimensional), with $M$ as in Theorem 2.1: if $I(A:C|B)_\rho=0$ then $[M,M^\dagger]=MM^\dagger-M^\dagger M=0$. Equivalently, $[M,M^\dagger]\ne0$ implies $I(A:C|B)_\rho\ne0$.
--
--   Differences from the source:
--   - encoding: finite-dimensional complex Hilbert spaces H_A, H_B, H_C (p. 1) → finite index types A, B, C : Type; operators are complex matrices indexed by A × (B × C); reason: every finite-dimensional space is ℂ^d for a finite type in Type; register order A, B, C fixed once for the mission
--   - reading: ρ_B^{-1/2} (not defined by the paper when ρ_B is singular) → generalized inverse square root cfc (x ↦ x^(-1/2)): λ^{-1/2} on positive eigenvalues, 0 on the kernel; reason: notation; Theorem 1.1, which the proof invokes, works under supp ρ ⊆ supp σ only, and the statements hold for singular ρ_B with this reading; no invertibility is assumed
--   - encoding: S(ρ) = −Tr(ρ log ρ), base of log not fixed → QAlgorithms.vnEntropy, log base 2 (0 log 0 = 0); reason: a vanishing statement does not depend on the base; base 2 is used mission-wide because of the Section 3 constants
--   - encoding: the implication and its contrapositive ('In other words, [M, M†] ≠ 0 implies I(A:C|B)ρ ≠ 0') → the implication only; reason: the two forms are logically equivalent
-- source:
--   L. Zhang, Conditional mutual information and self-commutator, arXiv:1212.5023v2, Corollary 2.3, p. 5

import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Definitions.hex_69.hex_0f.Def_ZhangCMISelfComm_CMI
import Definitions.hex_fd.hex_8b.Def_ZhangCMISelfComm_OperatorM
import Definitions.hex_5d.hex_12.Def_ZhangCMISelfComm_selfCommutator

open scoped Matrix

namespace ZhangCMISelfComm

/-- L. Zhang, arXiv:1212.5023v2, Corollary 2.3 (p. 5). For every density matrix `ρ = ρ_ABC`,
`I(A:C|B)_ρ = 0` implies `[M, M†] = MM† − M†M = 0` (equivalently, `[M, M†] ≠ 0` implies
`I(A:C|B)_ρ ≠ 0`). -/
theorem corollary_2_3 {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (ρ : Matrix (A × (B × C)) (A × (B × C)) ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ)
    (hI : cmi ρ = 0) : selfCommutator (opM ρ) = 0 := by sorry

end ZhangCMISelfComm

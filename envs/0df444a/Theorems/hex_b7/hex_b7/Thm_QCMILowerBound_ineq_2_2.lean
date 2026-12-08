-- Prove2me | Theorems.hex_b7.hex_b7.Thm_QCMILowerBound_ineq_2_2
-- name    : QCMILowerBound.ineq_2_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:28:09.709217+00:00
-- url     : https://prove2.me/theorems/b7b7dfbd-7d9b-54ee-b10a-2930b5e1c32f
-- title:
--   Inequality (2.2) — $I(A:C|B)_\rho\ge-2\log\operatorname{Tr}\big(\sqrt{\rho_{ABC}}\sqrt{\exp(\log\rho_{AB}+\log\rho_{BC}-\log\rho_B)}\big)$
-- statement:
--   Let $\rho=\rho_{ABC}$ be a density matrix on $\mathcal H_A\otimes\mathcal H_B\otimes\mathcal H_C$ (finite-dimensional) whose marginals $\rho_{AB}$ and $\rho_{BC}$ are positive definite. Then
--   $$I(A:C|B)_\rho\ \ge\ -2\log\operatorname{Tr}\Big(\sqrt{\rho_{ABC}}\sqrt{\exp(\log\rho_{AB}+\log\rho_{BC}-\log\rho_B)}\Big),\qquad(2.2)$$
--   with the natural logarithm and identities tensored onto the subsystem operators. The trace is a positive real number.
--
--   Differences from the source:
--   - encoding: finite-dimensional complex Hilbert spaces H_A, H_B, H_C (p. 1) → finite index types A, B, C : Type; operators are complex matrices indexed by A × (B × C); reason: every finite-dimensional space is ℂ^d for a finite type; register order A, B, C fixed once for the mission
--   - encoding: subsystem operators with identity factors suppressed (p. 2: log ρ_AB means log ρ_AB ⊗ 1_C) → padAB X = X ⊗ 1_C, padBC X = 1_A ⊗ X, padB X = 1_A ⊗ X ⊗ 1_C; reason: the paper's own convention made explicit
--   - reading: log, base not fixed by the paper → natural logarithm (Real.log; matrix log by functional calculus; entropies in nats); reason: the proofs pair log with exp (exp(−½ I(A:C|B)) = exp Tr(e^H K), p. 4), so the constants are nats constants
--   - reading: 'for a tripartite state ρ_ABC', with log ρ_AB, log ρ_BC, log ρ_B printed (undefined for singular marginals) → hypotheses: ρ_AB and ρ_BC positive definite (then ρ_B is positive definite); reason: the widest domain on which every printed logarithm is defined; no printed logarithm is evaluated at a singular matrix
--   - generalization: the proof works with invertible ρ_ABC (H = log ρ_ABC with Tr e^H = 1, p. 4) → ρ_ABC any density matrix with ρ_AB, ρ_BC positive definite; ρ_ABC may be singular (S(ρ_ABC) with 0 log 0 = 0); reason: specializes to every invertible ρ_ABC; still true for singular ρ_ABC because −2 log Tr(√ρ √Y) ≤ Tr ρ log ρ − Tr ρ log Y holds for every state ρ and positive definite Y, and the right side is I(A:C|B) for log Y = log ρ_AB + log ρ_BC − log ρ_B
--   - encoding: Tr(√X √Y) for positive semidefinite X and positive definite Y (a positive real number) → real part of the complex trace; reason: the trace is real (and positive) on the stated domain, so taking the real part changes no instance
-- source:
--   L. Zhang, J. Wu, A lower bound of quantum conditional mutual information, arXiv:1403.1424v2, Inequality (2.2), p. 4

import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_6a.hex_d0.Def_MomentPolytopes_QuantumFunctionals_Spectra
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Definitions.hex_96.hex_8e.Def_QCMILowerBound_CMI

open scoped Matrix ComplexOrder

namespace QCMILowerBound

/-- L. Zhang, J. Wu, arXiv:1403.1424v2, Inequality (2.2) (p. 4). For every density matrix
`ρ = ρ_ABC` on `H_A ⊗ H_B ⊗ H_C` (finite dimensional, register order `A × (B × C)`) whose marginals
`ρ_AB`, `ρ_BC` are positive definite,
`I(A:C|B)_ρ ≥ −2 log Tr(√ρ_ABC √exp(log ρ_AB + log ρ_BC − log ρ_B))`
(natural logarithm; identities tensored in; the trace is real and positive, its real part is
taken). -/
theorem ineq_2_2 {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (ρ : Matrix (A × (B × C)) (A × (B × C)) ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ)
    (hAB : (margAB ρ).PosDef) (hBC : (margBC ρ).PosDef) :
    cmi ρ ≥ -2 * Real.log (msqrt ρ * msqrt (mexp (padAB (mlog (margAB ρ)) +
      padBC (mlog (margBC ρ)) - padB (mlog (margB ρ))))).trace.re := by sorry

end QCMILowerBound

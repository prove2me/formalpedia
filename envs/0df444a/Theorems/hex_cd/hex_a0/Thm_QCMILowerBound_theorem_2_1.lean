-- Prove2me | Theorems.hex_cd.hex_a0.Thm_QCMILowerBound_theorem_2_1
-- name    : QCMILowerBound.theorem_2_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:28:24.8593+00:00
-- url     : https://prove2.me/theorems/cda0aa0d-9b34-534b-a737-9db2cedf43b0
-- title:
--   Theorem 2.1 — $I(A:C|B)_\rho\ge\|\sqrt{\rho_{ABC}}-\sqrt{\exp(\log\rho_{AB}-\log\rho_B+\log\rho_{BC})}\|_2^2$, and $I(A:C|B)_\rho=0$ iff $\log\rho_{ABC}+\log\rho_B=\log\rho_{AB}+\log\rho_{BC}$
-- statement:
--   Let $\rho=\rho_{ABC}$ be a density matrix on $\mathcal H_A\otimes\mathcal H_B\otimes\mathcal H_C$ (finite-dimensional); logarithms are natural and identities are tensored onto subsystem operators.
--
--   1. If $\rho_{AB}$ and $\rho_{BC}$ are positive definite, then
--   $$I(A:C|B)_\rho\ \ge\ \Big\|\sqrt{\rho_{ABC}}-\sqrt{\exp(\log\rho_{AB}-\log\rho_B+\log\rho_{BC})}\Big\|_2^2,\qquad(2.1)$$
--   where $\|\cdot\|_2$ is the Hilbert–Schmidt norm.
--   2. If $\rho_{ABC}$ is positive definite, then $I(A:C|B)_\rho=0$ if and only if $\log\rho_{ABC}+\log\rho_B=\log\rho_{AB}+\log\rho_{BC}$.
--
--   Differences from the source:
--   - encoding: finite-dimensional complex Hilbert spaces H_A, H_B, H_C (p. 1) → finite index types A, B, C : Type; operators are complex matrices indexed by A × (B × C); reason: every finite-dimensional space is ℂ^d for a finite type; register order A, B, C fixed once for the mission
--   - encoding: subsystem operators with identity factors suppressed (p. 2: log ρ_AB means log ρ_AB ⊗ 1_C) → padAB X = X ⊗ 1_C, padBC X = 1_A ⊗ X, padB X = 1_A ⊗ X ⊗ 1_C; reason: the paper's own convention made explicit
--   - reading: log, base not fixed by the paper → natural logarithm (Real.log; matrix log by functional calculus; entropies in nats); reason: the proofs pair log with exp (exp(−½ I(A:C|B)) = exp Tr(e^H K), p. 4), so the constants are nats constants
--   - reading: clause (2.1) 'for a tripartite state ρ_ABC', with log ρ_AB, log ρ_B, log ρ_BC printed (undefined for singular marginals) → clause (i) assumes ρ_AB and ρ_BC positive definite (then ρ_B is positive definite); reason: the widest domain on which every printed logarithm of (2.1) is defined; no printed logarithm is evaluated at a singular matrix
--   - generalization: the proof works with invertible ρ_ABC (H = log ρ_ABC with Tr e^H = 1, p. 4) → clause (i) allows singular ρ_ABC (S(ρ_ABC) with 0 log 0 = 0); reason: specializes to every invertible ρ_ABC; still true for singular ρ_ABC because −2 log Tr(√ρ √Y) ≤ Tr ρ log ρ − Tr ρ log Y for every state ρ and positive definite Y
--   - reading: 'In particular, I(A:C|B) = 0 iff log ρ_ABC + log ρ_B = log ρ_AB + log ρ_BC' for a tripartite state → clause (ii) assumes ρ_ABC positive definite; reason: log ρ_ABC is printed and is undefined for singular ρ_ABC; positive definite ρ_ABC has positive definite marginals, so every printed logarithm is defined
--   - encoding: ‖·‖₂ Hilbert-Schmidt norm, ‖·‖₁ trace norm → published MomentPolytopes.QuantumFunctionals.frobNorm X = √(Σ|X_ij|²) and WildeQIT.traceNorm X = Re Tr √(X†X); reason: the same norms; the trace of √(X†X) is real, so the real part changes no instance
-- source:
--   L. Zhang, J. Wu, A lower bound of quantum conditional mutual information, arXiv:1403.1424v2, Theorem 2.1, p. 4

import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_6a.hex_d0.Def_MomentPolytopes_QuantumFunctionals_Spectra
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Definitions.hex_96.hex_8e.Def_QCMILowerBound_CMI

open scoped Matrix ComplexOrder

namespace QCMILowerBound

/-- L. Zhang, J. Wu, arXiv:1403.1424v2, Theorem 2.1 (p. 4). Let `ρ = ρ_ABC` be a density matrix on
`H_A ⊗ H_B ⊗ H_C` (finite dimensional, register order `A × (B × C)`), natural logarithm, identities
tensored in.
(i) If `ρ_AB` and `ρ_BC` are positive definite, then
`I(A:C|B)_ρ ≥ ‖√ρ_ABC − √exp(log ρ_AB − log ρ_B + log ρ_BC)‖₂²` (Hilbert-Schmidt norm). (2.1)
(ii) If `ρ_ABC` is positive definite, then
`I(A:C|B)_ρ = 0 ↔ log ρ_ABC + log ρ_B = log ρ_AB + log ρ_BC`. -/
theorem theorem_2_1 {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (ρ : Matrix (A × (B × C)) (A × (B × C)) ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ) :
    ((margAB ρ).PosDef → (margBC ρ).PosDef →
      cmi ρ ≥ MomentPolytopes.QuantumFunctionals.frobNorm (msqrt ρ -
        msqrt (mexp (padAB (mlog (margAB ρ)) - padB (mlog (margB ρ)) +
          padBC (mlog (margBC ρ))))) ^ 2) ∧
    (ρ.PosDef →
      (cmi ρ = 0 ↔ mlog ρ + padB (mlog (margB ρ)) =
        padAB (mlog (margAB ρ)) + padBC (mlog (margBC ρ)))) := by sorry

end QCMILowerBound

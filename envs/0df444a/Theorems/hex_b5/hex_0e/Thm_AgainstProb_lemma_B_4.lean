-- Prove2me | Theorems.hex_b5.hex_0e.Thm_AgainstProb_lemma_B_4
-- name    : AgainstProb.lemma_B_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:32:05.111747+00:00
-- url     : https://prove2.me/theorems/b50e4ab5-1510-56c1-9dec-26d8b0d97f71
-- title:
--   Lemma B.4 — D^ρ_ψ is 2^{−H_min(ρ)+3/2}-Lipschitz in the 2-norm on U(d)
-- statement:
--   Let $d\in\mathbb N$, $\rho$ a density matrix on $\mathbb C^d$ and $|\psi\rangle$ a unit vector. For all unitaries $U,U'$,
--   $$|D^\rho_\psi(U)-D^\rho_\psi(U')|\le2^{-H_{\min}(\rho)+3/2}\,\|U-U'\|_2,$$
--   where $D^\rho_\psi(U)=|\langle\psi|U\rho U^\dagger|\psi\rangle-1/d|$ (B.9) and $\|\cdot\|_2$ is the Frobenius norm.
--
--   Differences from the source:
--   - reading: |ψ⟩ ∈ H → ψ a unit vector (IsUnitVec ψ); reason: the proof needs ‖ψ‖ = 1 ((B.12)-(B.13): cos θ = |⟨ψ|U|ψ⟩|, unit |ψ̄⟩ ⊥ |ψ⟩; (B.21): τ = (1/d)|ψ⟩⟨ψ|); D^ρ_ψ scales with ‖ψ‖², so the bound fails for non-unit ψ (excluded case); in Theorem 6 it is applied to eigenvectors |ψ_j⟩
--   - encoding: H a d-dimensional Hilbert space, U(H), ρ ∈ D(H), 2^{−H_min(ρ)}, the 2-norm → ℂ^d (Fin d → ℂ), Matrix.unitaryGroup (Fin d) ℂ, ρ positive semidefinite of trace 1, λ_max(ρ) = sup_{‖x‖=1} Re⟨x,ρx⟩ with H_min = −log₂ λ_max, and the Frobenius norm; reason: unitary equivalence with ℂ^d; ρ ≤ 2^{−H_min(ρ)}1 is the definition used on p. 22; ‖X‖₂ = (tr X†X)^{1/2} as in (B.18)
-- source:
--   arXiv:2601.18872v2, Lemma B.4, p. 22

import Mathlib
import Definitions.hex_16.hex_f8.Def_AgainstProb_Haar

open scoped ENNReal

namespace AgainstProb

/-- Lemma B.4 (arXiv:2601.18872v2, p. 22): on `H = ℂ^d`, for a state `ρ` and every unit vector
`|ψ⟩`, `D^ρ_ψ(U) = |⟨ψ| U ρ U† |ψ⟩ − 1/d|` is `2^{−H_min(ρ) + 3/2}`-Lipschitz with respect to the
2-norm on `U(d)`. -/
theorem lemma_B_4 (d : ℕ) (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : IsDensityMatrix ρ)
    (ψ : Fin d → ℂ) (hψ : IsUnitVec ψ) (U U' : Ud d) :
    |Dfun ρ ψ U - Dfun ρ ψ U'| ≤
      (2 : ℝ) ^ (-Hmin ρ + 3 / 2) *
        frob ((U : Matrix (Fin d) (Fin d) ℂ) - (U' : Matrix (Fin d) (Fin d) ℂ)) := by sorry

end AgainstProb

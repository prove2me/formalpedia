-- Prove2me | Theorems.hex_95.hex_9f.Thm_PlanckThermal_eq_B6
-- name    : PlanckThermal.eq_B6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:12:36.125749+00:00
-- url     : https://prove2.me/theorems/959faf35-ad5f-58ce-a101-550c762f8334
-- title:
--   Eq. (B.6) — generalized Heisenberg limit $F\le\tau^2\|H_1-H_2\|^2/\hbar^2$
-- statement:
--   Let a thermalization machine be given (ancilla $M$ of any finite dimension, continuous Hermitian control $K(t)$ on $S\otimes M$, initial density matrix $\rho_{SM}(0)$). For Hermitian $H_1,H_2$ on $S$, $\tau\ge0$ and the line $H_s=H_1+s(H_2-H_1)$, the quantum Fisher information of the global output satisfies, at every $s$,
--
--   $$
--   \langle\langle\partial_s\rho_{SM}(\tau,H_s)|\partial_s\rho_{SM}(\tau,H_s)\rangle\rangle_{\rho_{SM}(\tau,H_s)}\le\frac{\tau^2\,\|H_1-H_2\|^2}{\hbar^2}.
--   $$
--
--   Integrated along the line it yields the distance bound (B.7)–(B.8).
--
--   Differences from the source:
--   - encoding: system $S$ and machine $M$ "of no restricted size" → finite index types of any cardinality for $S$ and for the ancilla $M$; reason: all tools of the paper ((A.8)–(A.13), (B.4)) are stated for density matrices; every finite dimension is allowed
--   - reading: machine Hamiltonians $V_{SM}(t)$, $H_M(t)$ with no stated regularity → a continuous Hermitian control $K(t)=V_{SM}(t)+\mathbb 1\otimes H_M(t)$ on $S\otimes M$; reason: the Schrödinger equation (3) must have a solution; continuity guarantees a unique propagator. Excluded: discontinuous or merely measurable controls and instantaneous kicks
--   - encoding: $U(t)=\mathcal T\exp\big(\tfrac{i}{\hbar}\int_0^t H_{\rm tot}\big)$ (B.2) → $U$ solves $i\hbar\,\partial_tU=H_{\rm tot}(t)U$, $U(0)=\mathbb 1$; reason: the sign in (B.2) is a slip; (3) and (C.2) fix $\dot\rho=-\tfrac{i}{\hbar}[H,\rho]$
--   - encoding: $\lambda_{\max}(A)-\lambda_{\min}(A)$ (A.14) → supremum minus infimum of the Rayleigh quotient $\mathrm{Re}\langle v,Av\rangle$ over unit vectors; reason: for Hermitian $A$ these are its largest and smallest eigenvalues
--   - encoding: $F(\rho_\theta)=\mathrm{Tr}[\partial_\theta\rho_\theta J^{-1}_{\rho_\theta}[\partial_\theta\rho_\theta]]$ (A.13) → $\sum_{ij}2|(\partial_\theta\rho_\theta)_{ij}|^2/(p_i+p_j)$ in an eigenbasis, terms with $p_i+p_j=0$ omitted, entrywise derivative; reason: this is (A.12)–(A.13) with $J^{-1}_\rho$ acting on the support of $\rho$
-- source:
--   Abiuso, Rolandi, Calsamiglia, Sekatski, Perarnau-Llobet, An information-theoretic proof of the Planckian bound for thermalization, arXiv:2506.19188v1, Eq. (B.6), p. SM 3 (PDF p. 10)

import Mathlib
import Definitions.hex_fa.hex_e7.Def_PlanckThermal_Basic
import Definitions.hex_bc.hex_19.Def_PlanckThermal_QFI
import Definitions.hex_35.hex_67.Def_PlanckThermal_Machine

open Matrix
open scoped ComplexOrder

namespace PlanckThermal

/-- **Eq. (B.6)** (generalized Heisenberg limit, p. SM 3). For every thermalization machine, all
Hermitian `H₁, H₂` on `S`, `τ ≥ 0` and `s ∈ ℝ`, along `H_s = H₁ + s(H₂ − H₁)` the quantum Fisher
information of the global state satisfies
`⟨⟨∂ₛρ_SM(τ, H_s)|∂ₛρ_SM(τ, H_s)⟩⟩_{ρ_SM(τ, H_s)} ≤ τ²‖H₁ − H₂‖²/ℏ²`. -/
theorem eq_B6 {d : Type} [Fintype d] [DecidableEq d] (ℏ : ℝ) (hℏ : 0 < ℏ) (Mc : Machine d)
    (H₁ H₂ : Matrix d d ℂ) (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian) (τ : ℝ) (hτ : 0 ≤ τ)
    (s : ℝ) :
    qfi (fun x : ℝ => Mc.outSM ℏ (H₁ + (x : ℂ) • (H₂ - H₁)) τ) s ≤
      τ ^ 2 * specSeminorm (H₁ - H₂) ^ 2 / ℏ ^ 2 := by sorry

end PlanckThermal

-- Prove2me | Theorems.hex_4a.hex_66.Thm_PlanckThermal_eq_C13
-- name    : PlanckThermal.eq_C13
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:14:18.915364+00:00
-- url     : https://prove2.me/theorems/4a662f14-d84f-5491-a6cf-f2c128a41769
-- title:
--   Eqs. (C.13)–(C.14) — the Planckian bound $\tau\ge\beta\hbar\,\chi(\mathcal H,\varepsilon)$ for time-averaged thermalization
-- statement:
--   Let a thermalization machine satisfy Requirement 1: an ancilla $M$ of any finite dimension, a continuous Hermitian control $K(t)=V_{SM}(t)+\mathbb 1\otimes H_M(t)$ on $S\otimes M$ and an initial density matrix $\rho_{SM}(0)$, none of which depends on the system Hamiltonian; for each system Hamiltonian $H$ the output is $\rho_S(t,H)=\mathrm{Tr}_M\,U(t)\rho_{SM}(0)U(t)^\dagger$ with $i\hbar\,\partial_tU=(H\otimes\mathbb 1+K(t))U$, $U(0)=\mathbb 1$. Let $\hbar,\beta>0$, $\tau\ge0$, $\mu$ a probability measure concentrated on $[0,\tau]$, $\varepsilon\in\mathbb R$, and $\mathcal H$ a set of Hermitian operators on $S$. If the time-averaged outputs thermalize every Hamiltonian of $\mathcal H$ (condition (C.8)),
--
--   $$
--   D\Big(\int\rho_S(t,H)\,d\mu(t),\ \omega(\beta,H)\Big)\le\varepsilon\qquad\text{for all }H\in\mathcal H,
--   $$
--
--   then
--
--   $$
--   \tau\ge\beta\hbar\,\chi(\mathcal H,\varepsilon),\qquad\chi(\mathcal H,\varepsilon)=\max_{H^{(1)},H^{(2)}\in\mathcal H}\frac{2D\big(\omega_\beta(H^{(1)}),\omega_\beta(H^{(2)})\big)-4\varepsilon}{\beta\|H^{(1)}-H^{(2)}\|},
--   $$
--
--   with $D$ the Bures angle and $\|\cdot\|$ the spectral seminorm.
--
--   This is the paper's main result: one machine, fixed in advance, that thermalizes a nontrivial set of Hamiltonians within error $\varepsilon$ cannot do so faster than the Planckian time $\beta\hbar$ times a dimensionless factor fixed by the thermal states alone.
--
--   Differences from the source:
--   - encoding: $\max$ over pairs $H^{(1)},H^{(2)}$ → supremum in $\overline{\mathbb R}$ (EReal) over pairs with $\|H^{(1)}-H^{(2)}\|\neq0$ ($-\infty$ if there is none); reason: the quotient is undefined when $\|H^{(1)}-H^{(2)}\|=0$ (then the two Gibbs states coincide); the maximum need not be attained
--   - generalization: a weight function, $\tilde\rho_S=\int_0^\tau dt\,\mu(t)\rho_S(t)$, $\int_0^\tau\mu=1$ (C.7) → any probability measure $\mu$ concentrated on $[0,\tau]$; reason: includes every weight function and the point mass at $\tau$ (the main-text Result (6))
--   - encoding: system $S$ and machine $M$ "of no restricted size" → finite index types of any cardinality for $S$ and for the ancilla $M$; reason: all tools of the paper ((A.8)–(A.13), (B.4)) are stated for density matrices; every finite dimension is allowed
--   - reading: machine Hamiltonians $V_{SM}(t)$, $H_M(t)$ with no stated regularity → a continuous Hermitian control $K(t)=V_{SM}(t)+\mathbb 1\otimes H_M(t)$ on $S\otimes M$; reason: the Schrödinger equation (3) must have a solution; continuity guarantees a unique propagator. Excluded: discontinuous or merely measurable controls and instantaneous kicks
--   - encoding: $U(t)=\mathcal T\exp\big(\tfrac{i}{\hbar}\int_0^t H_{\rm tot}\big)$ (B.2) → $U$ solves $i\hbar\,\partial_tU=H_{\rm tot}(t)U$, $U(0)=\mathbb 1$; reason: the sign in (B.2) is a slip; (3) and (C.2) fix $\dot\rho=-\tfrac{i}{\hbar}[H,\rho]$
--   - encoding: $\lambda_{\max}(A)-\lambda_{\min}(A)$ (A.14) → supremum minus infimum of the Rayleigh quotient $\mathrm{Re}\langle v,Av\rangle$ over unit vectors; reason: for Hermitian $A$ these are its largest and smallest eigenvalues
--   - encoding: fidelity $F(\rho,\sigma)=(\mathrm{Tr}\sqrt{\sqrt\sigma\rho\sqrt\sigma})^2$ (A.1) → the published `WildeQIT.fidelity` $\|\sqrt\rho\sqrt\sigma\|_1^2$; reason: the two expressions agree on positive semidefinite matrices, the only arguments used
-- source:
--   Abiuso, Rolandi, Calsamiglia, Sekatski, Perarnau-Llobet, An information-theoretic proof of the Planckian bound for thermalization, arXiv:2506.19188v1, Eq. (C.13)–(C.14), p. SM 6 (PDF p. 13)

import Mathlib
import Definitions.hex_fa.hex_e7.Def_PlanckThermal_Basic
import Definitions.hex_35.hex_67.Def_PlanckThermal_Machine

open Matrix MeasureTheory

namespace PlanckThermal

/-- **Eqs. (C.13)–(C.14)** (the Planckian bound, main result, p. SM 6). Let a thermalization machine
(Requirement 1: an ancilla of any finite dimension, a continuous Hermitian control `K(t)` on
`S ⊗ M` and an initial density matrix, all independent of the system Hamiltonian) and a probability
measure `μ` concentrated on `[0, τ]` be given. If for every Hamiltonian `H` of a set `ℋ` the
time-averaged output `ρ̃_S(τ, H) = ∫ ρ_S(t, H) dμ(t)` is within Bures angle `ε` of the Gibbs state
`ω(β, H)` (condition (C.8)), then `τ ≥ βℏ χ(ℋ, ε)`, where
`χ(ℋ, ε) = max_{H⁽¹⁾, H⁽²⁾ ∈ ℋ} (2D(ω(β, H⁽¹⁾), ω(β, H⁽²⁾)) − 4ε)/(β‖H⁽¹⁾ − H⁽²⁾‖)`. -/
theorem eq_C13 {d : Type} [Fintype d] [DecidableEq d] (ℏ β : ℝ) (hℏ : 0 < ℏ) (hβ : 0 < β)
    (Mc : Machine d) (τ : ℝ) (hτ : 0 ≤ τ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Set.Icc 0 τ)ᶜ = 0) (ε : ℝ) (ℋ : Set (Matrix d d ℂ))
    (hℋ : ∀ H ∈ ℋ, H.IsHermitian) (hth : ThermalizesOn ℏ β ε Mc μ ℋ) :
    ((β * ℏ : ℝ) : EReal) * chi β ℋ ε ≤ (τ : EReal) := by sorry

end PlanckThermal

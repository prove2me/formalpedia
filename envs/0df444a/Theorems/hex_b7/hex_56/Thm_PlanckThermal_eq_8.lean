-- Prove2me | Theorems.hex_b7.hex_56.Thm_PlanckThermal_eq_8
-- name    : PlanckThermal.eq_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:14:17.265594+00:00
-- url     : https://prove2.me/theorems/b756926f-cf5b-59b7-a8e6-704272f3487e
-- title:
--   Eqs. (8), (F.13) — a machine thermalizing two Hamiltonians exactly at $\tau=2\hbar D(\omega_1,\omega_2)/\|H_1-H_2\|$
-- statement:
--   Let $H_1,H_2$ be Hermitian on $\mathbb C^d$ with $\kappa=H_2-H_1$, $\|\kappa\|>0$, let $|\!\uparrow\rangle,|\!\downarrow\rangle$ be unit eigenvectors of $\kappa$ for its largest and smallest eigenvalue, $\psi(0)=(|\!\uparrow\rangle+|\!\downarrow\rangle)/\sqrt2$, and $\psi_i(\tau)=e^{-i\tau(H_i-H_1)/\hbar}\psi(0)$ (the evolution with $V_S=-H_1$, (F.2)–(F.4)). Let $\beta>0$.
--
--   1. (F.5) $|\langle\psi_1(\tau)|\psi_2(\tau)\rangle|^2=\cos^2\big(\tau\|\kappa\|/(2\hbar)\big)$ for every $\tau$.
--   2. (F.6)–(F.12) At $\tau^*=2\hbar D(\omega(\beta,H_1),\omega(\beta,H_2))/\|H_1-H_2\|$ and for every finite-dimensional $M$ with $\dim M\ge d$ there is a single isometry $V:S\to S\otimes M$ with $\mathrm{Tr}_M\big[V|\psi_i(\tau^*)\rangle\langle\psi_i(\tau^*)|V^\dagger\big]=\omega(\beta,H_i)$ for $i=1,2$: the machine thermalizes both Hamiltonians exactly at $\tau^*$.
--   3. (8) $\tau^*=\tau_{\rm Pl}\,\chi(\{H_1,H_2\},0)$ with $\tau_{\rm Pl}=\hbar\beta$: the bound (6)/(C.13) holds with equality for $\varepsilon=0$.
--
--   Differences from the source:
--   - reading: a machine that applies the isometry $V$ at time $\tau$ → the construction itself: the states $\psi_i(\tau)$, the overlap formula, and an isometry $V$ with exact Gibbs marginals at $\tau^*$; reason: an instantaneous isometry is an idealized impulsive control outside a model with continuous control; the statement records exactly what the construction achieves
--   - generalization: purifications on "an extended system $SM$" → every finite-dimensional $M$ with $\dim M\ge\dim S$; reason: any such $M$ carries purifications of states of $S$
--   - encoding: $V$ maps $\psi_2(\tau)$ to $|\Psi_\sigma\rangle$ "up to an irrelevant phase" → the reduced states of $V\psi_i(\tau^*)$ equal $\omega(\beta,H_i)$; reason: a phase does not change the reduced state
--   - encoding: $\tau_{\rm Pl}=\hbar/(k_BT)$ → $\tau_{\rm Pl}=\hbar\beta$ ($k_B$ absorbed into $\beta$); reason: same quantity
--   - encoding: $\lambda_{\max}(A)-\lambda_{\min}(A)$ (A.14) → supremum minus infimum of the Rayleigh quotient $\mathrm{Re}\langle v,Av\rangle$ over unit vectors; reason: for Hermitian $A$ these are its largest and smallest eigenvalues
--   - encoding: fidelity $F(\rho,\sigma)=(\mathrm{Tr}\sqrt{\sqrt\sigma\rho\sqrt\sigma})^2$ (A.1) → the published `WildeQIT.fidelity` $\|\sqrt\rho\sqrt\sigma\|_1^2$; reason: the two expressions agree on positive semidefinite matrices, the only arguments used
-- source:
--   Abiuso, Rolandi, Calsamiglia, Sekatski, Perarnau-Llobet, An information-theoretic proof of the Planckian bound for thermalization, arXiv:2506.19188v1, Eq. (8) and Eq. (F.13), p. 4 (PDF p. 4)

import Mathlib
import Definitions.hex_fa.hex_e7.Def_PlanckThermal_Basic
import Definitions.hex_35.hex_67.Def_PlanckThermal_Machine

open Matrix
open scoped ComplexOrder

namespace PlanckThermal

/-- **Eq. (8) and Eq. (F.13)** (a machine saturating the Planckian bound for two Hamiltonians,
p. 4 and pp. SM 10–11). Let `H₁, H₂` be Hermitian with `κ = H₂ − H₁`, `‖κ‖ > 0`, let `|↑⟩, |↓⟩` be
unit eigenvectors of `κ` for its largest and smallest eigenvalue, `ψ(0) = (|↑⟩ + |↓⟩)/√2`, and
`ψᵢ(τ) = e^{−iτ(Hᵢ − H₁)/ℏ} ψ(0)` (the evolution with the interaction `V_S = −H₁`, (F.2)–(F.4)).
(a) `|⟨ψ₁(τ)|ψ₂(τ)⟩|² = cos²(τ‖κ‖/(2ℏ))` for every `τ` (F.5).
(b) At `τ* = 2ℏ D(ω(β, H₁), ω(β, H₂))/‖H₁ − H₂‖`, for every finite-dimensional `M` with
`dim M ≥ dim S` there is one isometry `V : S → S ⊗ M` with `Tr_M[V|ψᵢ(τ*)⟩⟨ψᵢ(τ*)|V†] = ω(β, Hᵢ)`
for `i = 1, 2` (F.6)–(F.12): the machine thermalizes both Hamiltonians exactly at `τ*`.
(c) `τ* = τ_Pl · χ({H₁, H₂}, 0)` with `τ_Pl = ℏβ`: Eq. (6)/(C.13) holds with equality for `ε = 0`. -/
theorem eq_8 {d : Type} [Fintype d] [DecidableEq d] (ℏ β : ℝ) (hℏ : 0 < ℏ) (hβ : 0 < β)
    (H₁ H₂ : Matrix d d ℂ) (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian)
    (hκ : specSeminorm (H₂ - H₁) ≠ 0) (up dn : d → ℂ) (hup : star up ⬝ᵥ up = 1)
    (hdn : star dn ⬝ᵥ dn = 1)
    (hupe : (H₂ - H₁) *ᵥ up = (lamMax (H₂ - H₁) : ℂ) • up)
    (hdne : (H₂ - H₁) *ᵥ dn = (lamMin (H₂ - H₁) : ℂ) • dn) :
    let ψ0 : d → ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ) • (up + dn)
    let ψ : Matrix d d ℂ → ℝ → d → ℂ := fun H τ =>
      NormedSpace.exp (-((Complex.I * (τ / ℏ : ℝ)) • (H - H₁))) *ᵥ ψ0
    let τs : ℝ := 2 * ℏ * buresAngle (gibbs β H₁) (gibbs β H₂) / specSeminorm (H₁ - H₂)
    (∀ τ : ℝ, ‖star (ψ H₁ τ) ⬝ᵥ ψ H₂ τ‖ ^ 2 =
        Real.cos (τ * specSeminorm (H₂ - H₁) / (2 * ℏ)) ^ 2) ∧
    (∀ (m : Type) [Fintype m] [DecidableEq m], Fintype.card d ≤ Fintype.card m →
      ∃ V : Matrix (d × m) d ℂ, Vᴴ * V = 1 ∧
        WildeQIT.partialTraceRight (V * Matrix.vecMulVec (ψ H₁ τs) (star (ψ H₁ τs)) * Vᴴ) =
          gibbs β H₁ ∧
        WildeQIT.partialTraceRight (V * Matrix.vecMulVec (ψ H₂ τs) (star (ψ H₂ τs)) * Vᴴ) =
          gibbs β H₂) ∧
    ((ℏ * β : ℝ) : EReal) * chi β {H₁, H₂} 0 = (τs : EReal) := by sorry

end PlanckThermal

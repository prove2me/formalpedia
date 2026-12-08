-- Prove2me | Theorems.hex_70.hex_29.Thm_RenyiCMI_corollary_26
-- name    : RenyiCMI.corollary_26
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:48:29.509134+00:00
-- url     : https://prove2.me/theorems/70298915-b70b-550d-8c53-5f6a2fabf899
-- title:
--   Corollary 26: every derived sandwiched Rényi CMI from (6.39) is monotone under operations on $B$, from (6.40) under operations on $A$, $\alpha\in[1/2,1)\cup(1,\infty)$
-- statement:
--   Let $\rho_{ABC}$ be a positive definite state and $\alpha\in[1/2,1)\cup(1,\infty)$. Every sandwiched Rényi generalization of the conditional mutual information derived from $\tilde\Delta_\alpha$ in the orderings $(\tau,\omega,\theta)$, $(\omega,\tau,\theta)$ (6.39) — any of the fifteen optimizations of Proposition 2 over states obeying (4.3), which are then positive definite — is non-increasing under quantum operations on $B$, and every one derived from $(\omega,\theta,\tau)$, $(\theta,\omega,\tau)$ (6.40) under quantum operations on $A$.
--
--   Differences from the source:
--   - reading: "all Rényi generalizations … derived from" the orderings, optimized over states satisfying (4.3) → for every one of the fifteen Proposition 2 templates t (Template) with Δ replaced by the given ordering (derivedRenyi / derivedSandwiched o t), the fixed marginals being those of the input resp. output state; reason: the paper builds its generalizations "by using the different optimizations summarized in Proposition 2 and the different orderings" (p. 14)
--   - reading: τ_AC, θ_BC, ω_C ∈ S(H)++ in the hypotheses → the optimization variables range over the states obeying (4.3), which for positive definite ρ_ABC are exactly the positive definite states; reason: the support condition with a positive definite ρ forces full support of I ⊗ τ etc.
--   - encoding: states ρ ∈ S(H) on finite-dimensional Hilbert spaces H_A, H_B, H_C → matrices over finite types with WildeQIT.IsDensityOperator (PSD, trace one); tripartite operators on A × (B × C); reason: finite-dimensional, the same objects (p. 5)
--   - encoding: S(H)++ → Matrix.PosDef together with WildeQIT.IsDensityOperator; reason: the same set (p. 5)
--   - encoding: powers and logarithms of PSD operators with generalized inverses and implicit identities (p. 6, p. 8) → gpow X p = cfc (x ↦ if x = 0 then 0 else x^p), mlog = cfc Real.log, embeddings onAC / onBC / onC = I ⊗ ·; supports compared as ranges of the embedded operators; reason: exactly the convention of Section 3 (X^0 = support projection, log 0 := 0 on the kernel, natural log)
--   - encoding: Δ_α(ρ, X, Y, Z) / Δ̃_α(ρ, X, Y, Z), the variant fixed by the order of the last three arguments → deltaα o ρ τ ω θ α / deltaTα o ρ τ ω θ α with an explicit o : Ordering and fixed argument roles ρ, τ_AC, ω_C, θ_BC; reason: the paper identifies each variant by the operator ordering of its last three arguments (p. 14); same quantity
--   - encoding: real Rényi quantities (α−1)⁻¹ log Q, with the value ±∞ possible → EReal-valued (α−1)⁻¹ · elog Q with elog 0 = −∞; infima and suprema in EReal; reason: Lean convention; equal to the paper's value wherever it is finite; no default value enters
--   - encoding: quantum operations N_{A→A′}, M_{B→B′} (CPTP maps, p. 6) → ℂ-linear maps with the published MomentPolytopes.QuantumFunctionals.IsCPTP, acting as N ⊗ id (chanFirst) or id_A ⊗ M ⊗ id_C (chanMid); A′, B′ arbitrary finite types; reason: the standard definition of a channel; same maps
-- source:
--   M. Berta, K. P. Seshadreesan, M. M. Wilde, Rényi generalizations of the conditional quantum mutual information, arXiv:1403.6102v6, Corollary 26, p. 23 (PDF 23)

import Mathlib
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_15.hex_c5.Def_MomentPolytopes_QuantumFunctionals_RelativeEntropy
import Definitions.hex_3d.hex_33.Def_RenyiCMI_Basic
import Definitions.hex_dd.hex_4b.Def_RenyiCMI_Core
import Definitions.hex_9b.hex_f3.Def_RenyiCMI_Optimized

namespace RenyiCMI

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

/-- **Corollary 26** (arXiv:1403.6102v6, p. 23). For positive definite `ρ_ABC` and
`α ∈ [1/2,1) ∪ (1,∞)`, every sandwiched Rényi generalization derived (Proposition 2's fifteen
optimizations, states obeying (4.3), hence positive definite) from `(τ,ω,θ)`, `(ω,τ,θ)` (6.39) is
non-increasing under quantum operations on `B`, and every one derived from `(ω,θ,τ)`, `(θ,ω,τ)`
(6.40) under quantum operations on `A`. -/
theorem corollary_26 {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C]
    {A' B' : Type} [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B']
    (ρ : Matrix (A × B × C) (A × B × C) ℂ) (hρ : WildeQIT.IsDensityOperator ρ) (hpd : ρ.PosDef) (α : ℝ) (hα : α ∈ Set.Ico (1 / 2) 1 ∪ Set.Ioi 1) :
    (∀ o ∈ ({Ordering.tau_omega_theta, Ordering.omega_tau_theta} : Set Ordering),
      ∀ t : Template, ∀ M : Matrix B B ℂ →ₗ[ℂ] Matrix B' B' ℂ, MomentPolytopes.QuantumFunctionals.IsCPTP M →
        derivedSandwiched o t (chanMid M ρ) α ≤ derivedSandwiched o t ρ α) ∧
    (∀ o ∈ ({Ordering.omega_theta_tau, Ordering.theta_omega_tau} : Set Ordering),
      ∀ t : Template, ∀ N : Matrix A A ℂ →ₗ[ℂ] Matrix A' A' ℂ, MomentPolytopes.QuantumFunctionals.IsCPTP N →
        derivedSandwiched o t (chanFirst N ρ) α ≤ derivedSandwiched o t ρ α) := by sorry

end RenyiCMI

-- Prove2me | Theorems.hex_81.hex_69.Thm_RenyiCMI_corollary_15
-- name    : RenyiCMI.corollary_15
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:46:38.120402+00:00
-- url     : https://prove2.me/theorems/8169ed78-b8f6-51ca-a35b-da47451cfcd0
-- title:
--   Corollary 15: every derived Rényi CMI from (5.33) is monotone under operations on $B$, from (5.34) under operations on $A$, $\alpha\in[0,1)\cup(1,2]$
-- statement:
--   Let $\rho_{ABC}$ be a state and $\alpha\in[0,1)\cup(1,2]$. Every Rényi generalization of the conditional mutual information derived from $\Delta_\alpha$ in the orderings $(\tau,\omega,\theta)$, $(\omega,\tau,\theta)$ (5.33) — any of the fifteen optimizations of Proposition 2, over states satisfying (4.3) — is non-increasing under quantum operations $\mathcal M_{B\to B'}$, and every one derived from $(\omega,\theta,\tau)$, $(\theta,\omega,\tau)$ (5.34) is non-increasing under quantum operations $\mathcal N_{A\to A'}$.
--
--   Differences from the source:
--   - reading: "all Rényi generalizations … derived from" the orderings, optimized over states satisfying (4.3) → for every one of the fifteen Proposition 2 templates t (Template) with Δ replaced by the given ordering (derivedRenyi / derivedSandwiched o t), the fixed marginals being those of the input resp. output state; reason: the paper builds its generalizations "by using the different optimizations summarized in Proposition 2 and the different orderings" (p. 14)
--   - encoding: states ρ ∈ S(H) on finite-dimensional Hilbert spaces H_A, H_B, H_C → matrices over finite types with WildeQIT.IsDensityOperator (PSD, trace one); tripartite operators on A × (B × C); reason: finite-dimensional, the same objects (p. 5)
--   - encoding: powers and logarithms of PSD operators with generalized inverses and implicit identities (p. 6, p. 8) → gpow X p = cfc (x ↦ if x = 0 then 0 else x^p), mlog = cfc Real.log, embeddings onAC / onBC / onC = I ⊗ ·; supports compared as ranges of the embedded operators; reason: exactly the convention of Section 3 (X^0 = support projection, log 0 := 0 on the kernel, natural log)
--   - encoding: Δ_α(ρ, X, Y, Z) / Δ̃_α(ρ, X, Y, Z), the variant fixed by the order of the last three arguments → deltaα o ρ τ ω θ α / deltaTα o ρ τ ω θ α with an explicit o : Ordering and fixed argument roles ρ, τ_AC, ω_C, θ_BC; reason: the paper identifies each variant by the operator ordering of its last three arguments (p. 14); same quantity
--   - encoding: real Rényi quantities (α−1)⁻¹ log Q, with the value ±∞ possible → EReal-valued (α−1)⁻¹ · elog Q with elog 0 = −∞; infima and suprema in EReal; reason: Lean convention; equal to the paper's value wherever it is finite; no default value enters
--   - encoding: quantum operations N_{A→A′}, M_{B→B′} (CPTP maps, p. 6) → ℂ-linear maps with the published MomentPolytopes.QuantumFunctionals.IsCPTP, acting as N ⊗ id (chanFirst) or id_A ⊗ M ⊗ id_C (chanMid); A′, B′ arbitrary finite types; reason: the standard definition of a channel; same maps
-- source:
--   M. Berta, K. P. Seshadreesan, M. M. Wilde, Rényi generalizations of the conditional quantum mutual information, arXiv:1403.6102v6, Corollary 15, p. 18 (PDF 18)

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

/-- **Corollary 15** (arXiv:1403.6102v6, p. 18). For `α ∈ [0,1) ∪ (1,2]`, every Rényi generalization
of the conditional mutual information derived (by the fifteen optimizations of Proposition 2 over
states obeying (4.3)) from the orderings `(τ,ω,θ)`, `(ω,τ,θ)` of `Δ_α` (5.33) is non-increasing under
quantum operations on `B`, and every one derived from `(ω,θ,τ)`, `(θ,ω,τ)` (5.34) under quantum
operations on `A`. -/
theorem corollary_15 {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C]
    {A' B' : Type} [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B']
    (ρ : Matrix (A × B × C) (A × B × C) ℂ) (hρ : WildeQIT.IsDensityOperator ρ) (α : ℝ) (hα : α ∈ Set.Ico 0 1 ∪ Set.Ioc 1 2) :
    (∀ o ∈ ({Ordering.tau_omega_theta, Ordering.omega_tau_theta} : Set Ordering),
      ∀ t : Template, ∀ M : Matrix B B ℂ →ₗ[ℂ] Matrix B' B' ℂ, MomentPolytopes.QuantumFunctionals.IsCPTP M →
        derivedRenyi o t (chanMid M ρ) α ≤ derivedRenyi o t ρ α) ∧
    (∀ o ∈ ({Ordering.omega_theta_tau, Ordering.theta_omega_tau} : Set Ordering),
      ∀ t : Template, ∀ N : Matrix A A ℂ →ₗ[ℂ] Matrix A' A' ℂ, MomentPolytopes.QuantumFunctionals.IsCPTP N →
        derivedRenyi o t (chanFirst N ρ) α ≤ derivedRenyi o t ρ α) := by sorry

end RenyiCMI

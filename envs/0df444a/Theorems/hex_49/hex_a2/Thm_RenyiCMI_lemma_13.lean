-- Prove2me | Theorems.hex_49.hex_a2.Thm_RenyiCMI_lemma_13
-- name    : RenyiCMI.lemma_13
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:45:31.105468+00:00
-- url     : https://prove2.me/theorems/49a240d7-3d35-514a-ac44-8d051cee2559
-- title:
--   Lemma 13 (corrected: for $\alpha\in(1,2]$ needs $\operatorname{supp}\rho\subseteq\operatorname{supp}\theta_{BC}$ resp. $\operatorname{supp}\tau_{AC}$): monotonicity of $\Delta_\alpha$ on one system
-- statement:
--   Let $\rho_{ABC},\tau_{AC},\theta_{BC},\omega_C$ be states, $\mathcal N_{A\to A'}$, $\mathcal M_{B\to B'}$ quantum operations and $\alpha\in[0,1)\cup(1,2]$. Suppose the non-orthogonality condition (5.5) holds for the ordering in question and, if $\alpha\in(1,2]$, that $\operatorname{supp}\rho_{ABC}\subseteq\operatorname{supp}(I_A\otimes\theta_{BC})$ for the two inequalities under $\mathcal M$, resp. $\operatorname{supp}\rho_{ABC}\subseteq\operatorname{supp}(I_B\otimes\tau_{AC})$ for the two under $\mathcal N$. Then
--   $$\Delta_\alpha(\rho,\tau,\omega,\theta)\ge\Delta_\alpha(\mathcal M(\rho),\tau,\omega,\mathcal M(\theta)),\ \ \Delta_\alpha(\rho,\omega,\tau,\theta)\ge\Delta_\alpha(\mathcal M(\rho),\omega,\tau,\mathcal M(\theta)),$$
--   $$\Delta_\alpha(\rho,\omega,\theta,\tau)\ge\Delta_\alpha(\mathcal N(\rho),\omega,\theta,\mathcal N(\tau)),\ \ \Delta_\alpha(\rho,\theta,\omega,\tau)\ge\Delta_\alpha(\mathcal N(\rho),\theta,\omega,\mathcal N(\tau))\qquad(5.23)\text{-}(5.26)$$
--   (orderings $(\tau,\omega,\theta)$, $(\omega,\tau,\theta)$, $(\omega,\theta,\tau)$, $(\theta,\omega,\tau)$).
--
--   Differences from the source:
--   - correction: (5.23)-(5.26) for α ∈ (1,2] under (5.5) alone → for α ∈ (1,2], (5.23)-(5.24) assume in addition supp ρ_ABC ⊆ supp(I_A ⊗ θ_BC) and (5.25)-(5.26) supp ρ_ABC ⊆ supp(I_B ⊗ τ_AC); α ∈ [0,1) unchanged; reason: counterexample to (5.23) as printed: A, C trivial, B a qubit, τ = ω = 1, ρ_B = I/2, θ_B = |0⟩⟨0|, M = Tr_B; (5.5) holds, the left side is −α log 2/(α−1) < 0 and the right side 0 (with A and B exchanged, counterexamples to (5.25)-(5.26)); the failure is the support of the operator that the channel acts on: with θ_BC positive definite and τ_AC, ω_C arbitrary (rank-deficient), 800 random trials of (5.23)-(5.24) at α ∈ (1,2] showed no violation — excluded cases: α ∈ (1,2] with supp ρ_ABC ⊄ supp θ_BC (resp. supp τ_AC)
--   - reading: "suppose that the non-orthogonality condition in (5.5) holds" (printed for the ordering (τ, ω, θ)) → each inequality assumes (5.5) for its own ordering: NonOrth o ρ τ ω θ α; reason: (5.5) is written for (5.3); the inequalities (5.24)-(5.26) concern other orderings, whose analogue of (5.5) is the same condition with the factors reordered
--   - encoding: states ρ ∈ S(H) on finite-dimensional Hilbert spaces H_A, H_B, H_C → matrices over finite types with WildeQIT.IsDensityOperator (PSD, trace one); tripartite operators on A × (B × C); reason: finite-dimensional, the same objects (p. 5)
--   - encoding: powers and logarithms of PSD operators with generalized inverses and implicit identities (p. 6, p. 8) → gpow X p = cfc (x ↦ if x = 0 then 0 else x^p), mlog = cfc Real.log, embeddings onAC / onBC / onC = I ⊗ ·; supports compared as ranges of the embedded operators; reason: exactly the convention of Section 3 (X^0 = support projection, log 0 := 0 on the kernel, natural log)
--   - encoding: Δ_α(ρ, X, Y, Z) / Δ̃_α(ρ, X, Y, Z), the variant fixed by the order of the last three arguments → deltaα o ρ τ ω θ α / deltaTα o ρ τ ω θ α with an explicit o : Ordering and fixed argument roles ρ, τ_AC, ω_C, θ_BC; reason: the paper identifies each variant by the operator ordering of its last three arguments (p. 14); same quantity
--   - encoding: real Rényi quantities (α−1)⁻¹ log Q, with the value ±∞ possible → EReal-valued (α−1)⁻¹ · elog Q with elog 0 = −∞; infima and suprema in EReal; reason: Lean convention; equal to the paper's value wherever it is finite; no default value enters
--   - encoding: quantum operations N_{A→A′}, M_{B→B′} (CPTP maps, p. 6) → ℂ-linear maps with the published MomentPolytopes.QuantumFunctionals.IsCPTP, acting as N ⊗ id (chanFirst) or id_A ⊗ M ⊗ id_C (chanMid); A′, B′ arbitrary finite types; reason: the standard definition of a channel; same maps
-- source:
--   M. Berta, K. P. Seshadreesan, M. M. Wilde, Rényi generalizations of the conditional quantum mutual information, arXiv:1403.6102v6, Lemma 13, p. 17 (PDF 17)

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

/-- **Lemma 13** (arXiv:1403.6102v6, p. 17, Eqs. (5.23)-(5.26)), corrected for `α ∈ (1,2]`. For
CPTP `N : A → A'`, `M : B → B'` and `α ∈ [0,1) ∪ (1,2]`: under the non-orthogonality condition
(5.5) of the ordering in question, and for `α ∈ (1,2]` additionally `supp ρ_ABC ⊆ supp(I_A ⊗ θ_BC)`
(for the `M` inequalities) resp. `supp ρ_ABC ⊆ supp(I_B ⊗ τ_AC)` (for the `N` inequalities),
`Δ_α` in the orderings `(τ,ω,θ)`, `(ω,τ,θ)` does not increase under `M` applied to `ρ` and `θ`, and in
the orderings `(ω,θ,τ)`, `(θ,ω,τ)` under `N` applied to `ρ` and `τ`. -/
theorem lemma_13 {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C]
    {A' B' : Type} [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B']
    (ρ : Matrix (A × B × C) (A × B × C) ℂ) (hρ : WildeQIT.IsDensityOperator ρ)
    (τ : Matrix (A × C) (A × C) ℂ) (hτ : WildeQIT.IsDensityOperator τ)
    (θ : Matrix (B × C) (B × C) ℂ) (hθ : WildeQIT.IsDensityOperator θ)
    (ω : Matrix C C ℂ) (hω : WildeQIT.IsDensityOperator ω)
    (N : Matrix A A ℂ →ₗ[ℂ] Matrix A' A' ℂ) (hN : MomentPolytopes.QuantumFunctionals.IsCPTP N)
    (M : Matrix B B ℂ →ₗ[ℂ] Matrix B' B' ℂ) (hM : MomentPolytopes.QuantumFunctionals.IsCPTP M)
    (α : ℝ) (hα : α ∈ Set.Ico 0 1 ∪ Set.Ioc 1 2) :
    (NonOrth .tau_omega_theta ρ τ ω θ α → (1 < α → suppLE ρ (onBC A θ)) →
      deltaα .tau_omega_theta (chanMid M ρ) τ ω (chanFirst M θ) α ≤ deltaα .tau_omega_theta ρ τ ω θ α) ∧
    (NonOrth .omega_tau_theta ρ τ ω θ α → (1 < α → suppLE ρ (onBC A θ)) →
      deltaα .omega_tau_theta (chanMid M ρ) τ ω (chanFirst M θ) α ≤ deltaα .omega_tau_theta ρ τ ω θ α) ∧
    (NonOrth .omega_theta_tau ρ τ ω θ α → (1 < α → suppLE ρ (onAC B τ)) →
      deltaα .omega_theta_tau (chanFirst N ρ) (chanFirst N τ) ω θ α ≤ deltaα .omega_theta_tau ρ τ ω θ α) ∧
    (NonOrth .theta_omega_tau ρ τ ω θ α → (1 < α → suppLE ρ (onAC B τ)) →
      deltaα .theta_omega_tau (chanFirst N ρ) (chanFirst N τ) ω θ α ≤ deltaα .theta_omega_tau ρ τ ω θ α) := by sorry

end RenyiCMI

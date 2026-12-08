-- Prove2me | Theorems.hex_85.hex_91.Thm_FurrerMinMax_lemma_9
-- name    : FurrerMinMax.lemma_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:06:17.730307+00:00
-- url     : https://prove2.me/theorems/85914a69-37f0-5854-b99b-bb03f7b17e67
-- title:
--   Lemma 9: monotonicity of $\Lambda(\rho^k|\sigma^k)$, $\Lambda(\rho^k|B)$ and $\Lambda(\rho^k_{AC}|C)$ along projected states (corrected: $k\to\infty$)
-- statement:
--   Let $\rho_{AB}\in\mathcal S(H_A\otimes H_B)$ and $\sigma_B\in\mathcal S(H_B)$ (separable spaces), $(P^A_k,P^B_k)$ a generator of projected states, $\rho^k_{AB}$ the projected states and $\sigma^k_B=P^B_k\sigma_BP^B_k$.
--
--   (i) $\Lambda(\rho^k_{AB}|\sigma^k_B)$ and $\Lambda(\rho^k_{AB}|B)$ are nondecreasing in $k$, the first bounded by $\Lambda(\rho_{AB}|\sigma_B)$ and the second by $\Lambda(\rho_{AB}|B)$.
--
--   (ii) For every purification $\rho_{ABC}=|\psi\rangle\langle\psi|$ of $\rho_{AB}$ with separable purifying system $H_C$, with $\rho^k_{ABC}=(P^A_k\otimes P^B_k\otimes\mathrm{id}_C)\rho_{ABC}(P^A_k\otimes P^B_k\otimes\mathrm{id}_C)$ and $\rho^k_{AC}=\operatorname{tr}_B\rho^k_{ABC}$, $\Lambda(\rho^k_{AC}|C)$ is nondecreasing and bounded by $\Lambda(\rho_{AC}|C)$.
--
--   Differences from the source:
--   - encoding: separable Hilbert spaces H_A, H_B, … and their tensor products → ℓ²(α), ℓ²(β), … over countable (finite or countably infinite) index types; H_A ⊗ H_B = ℓ²(α × β), regroupings of factors = regroupings of index types; reason: every separable Hilbert space is unitarily equivalent to ℓ²(ι) for a countable ι, and all quantities involved are unitarily invariant; finite dimensions are included
--   - encoding: entropies in [−∞, +∞], Λ in [0, ∞], limits in the extended reals → EReal-valued entropies, ℝ≥0∞-valued Λ, trace and trace norm, limits as Filter.Tendsto; reason: Lean convention; same values, ±∞ represented by ⊥/⊤
--   - correction: convergence in the weak/strong operator topology defined with lim_{k→0} (p. 3) → limits as k → ∞ (WOTTendsto, SOTTendsto use Filter.atTop); reason: typo: the sequences are indexed by k ∈ ℕ, p. 4 says "as k → ∞" and Proposition 1 writes lim_{k→∞}; a limit k → 0 of a sequence is meaningless
--   - encoding: Λ(ρ|σ) = inf{λ ∈ ℝ | λ id_A ⊗ σ ≥ ρ} → infimum of max(λ, 0) in [0, ∞]; reason: identical unless ρ = σ = 0, where the real infimum is −∞ and −log Λ is undefined in the source; then Λ = 0 and H_min = +∞
--   - encoding: "for an arbitrary but fixed purification" (ii) → for every purification ψ ∈ ℓ²((α × β) × γ), γ countable; reason: the statement is universal in the purification
-- source:
--   arXiv:1004.1386v2, Lemma 9, p. 14

import Mathlib
import Definitions.hex_79.hex_04.Def_FurrerMinMax_Entropies

set_option autoImplicit false

open scoped ENNReal InnerProductSpace
open Filter Topology

namespace FurrerMinMax

/-- Lemma 9 (arXiv:1004.1386v2, p. 14). Let `ρ_AB ∈ S(H_A ⊗ H_B)`, `σ_B ∈ S(H_B)`, `(P_k^A, P_k^B)` a
generator of projected states, `ρ^k_AB` the projected states and `σ^k_B = P_k^B σ_B P_k^B`.
(i) `Λ(ρ^k|σ^k)` and `Λ(ρ^k|B)` are nondecreasing in `k`, bounded by `Λ(ρ_AB|σ_B)` and `Λ(ρ_AB|B)`.
(ii) For every purification `ρ_ABC = |ψ⟩⟨ψ|` of `ρ_AB` with separable purifying system `H_C`, and
`ρ^k_AC = tr_B ρ^k_ABC`, `ρ^k_ABC = (P_k^A ⊗ P_k^B ⊗ id_C) ρ_ABC (P_k^A ⊗ P_k^B ⊗ id_C)`,
`Λ(ρ^k_AC|C)` is nondecreasing and bounded by `Λ(ρ_AC|C)`. -/
theorem lemma_9 {α β : Type*} [Countable α] [Countable β] (ρ : Op (α × β)) (hρ : IsState ρ)
    (σ : Op β) (hσ : IsState σ) (PA : ℕ → Op α) (PB : ℕ → Op β) (hG : IsGenerator PA PB) :
    (Monotone (fun k => Lam (projState PA PB ρ k) (PB k * σ * PB k)) ∧
      (∀ k, Lam (projState PA PB ρ k) (PB k * σ * PB k) ≤ Lam ρ σ) ∧
      Monotone (fun k => LamB (projState PA PB ρ k)) ∧
      (∀ k, LamB (projState PA PB ρ k) ≤ LamB ρ)) ∧
    (∀ (γ : Type) [Countable γ] (ψ : Hil ((α × β) × γ)), IsPurification ψ ρ →
      Monotone (fun k => LamB (margAC (kron (kron (PA k) (PB k)) (1 : Op γ) * ketbra ψ *
        kron (kron (PA k) (PB k)) (1 : Op γ)))) ∧
      ∀ k, LamB (margAC (kron (kron (PA k) (PB k)) (1 : Op γ) * ketbra ψ *
        kron (kron (PA k) (PB k)) (1 : Op γ))) ≤ LamB (margAC (ketbra ψ))) := by sorry

end FurrerMinMax

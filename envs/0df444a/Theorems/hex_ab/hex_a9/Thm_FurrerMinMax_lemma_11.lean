-- Prove2me | Theorems.hex_ab.hex_a9.Thm_FurrerMinMax_lemma_11
-- name    : FurrerMinMax.lemma_11
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:06:22.835984+00:00
-- url     : https://prove2.me/theorems/aba9db7c-311f-572a-9862-ea7cce7f40c0
-- title:
--   Lemma 11: $\Lambda(\rho|B)=\lim_k\Lambda(\rho^k|B)$ and attainment of (6) (corrected: $k\to\infty$)
-- statement:
--   For $\rho_{AB}\in\mathcal S(H_A\otimes H_B)$ (separable spaces) and projected states $\rho^k_{AB}$ relative to a generator $(P^A_k,P^B_k)$:
--   $$\Lambda(\rho_{AB}|B)=\lim_{k\to\infty}\Lambda(\rho^k_{AB}|B)\qquad\text{(B4) in }[0,\infty],$$
--   and the infimum in Eq. (6) is attained if $\Lambda(\rho_{AB}|B)$ is finite: some $\tilde\sigma_B\in\tau_1^+(H_B)$ has $\mathrm{id}_A\otimes\tilde\sigma_B\ge\rho_{AB}$ and $\operatorname{tr}\tilde\sigma_B=\Lambda(\rho_{AB}|B)$.
--
--   Differences from the source:
--   - encoding: separable Hilbert spaces H_A, H_B, … and their tensor products → ℓ²(α), ℓ²(β), … over countable (finite or countably infinite) index types; H_A ⊗ H_B = ℓ²(α × β), regroupings of factors = regroupings of index types; reason: every separable Hilbert space is unitarily equivalent to ℓ²(ι) for a countable ι, and all quantities involved are unitarily invariant; finite dimensions are included
--   - encoding: entropies in [−∞, +∞], Λ in [0, ∞], limits in the extended reals → EReal-valued entropies, ℝ≥0∞-valued Λ, trace and trace norm, limits as Filter.Tendsto; reason: Lean convention; same values, ±∞ represented by ⊥/⊤
--   - correction: convergence in the weak/strong operator topology defined with lim_{k→0} (p. 3) → limits as k → ∞ (WOTTendsto, SOTTendsto use Filter.atTop); reason: typo: the sequences are indexed by k ∈ ℕ, p. 4 says "as k → ∞" and Proposition 1 writes lim_{k→∞}; a limit k → 0 of a sequence is meaningless
-- source:
--   arXiv:1004.1386v2, Lemma 11, p. 15

import Mathlib
import Definitions.hex_79.hex_04.Def_FurrerMinMax_Entropies

set_option autoImplicit false

open scoped ENNReal InnerProductSpace
open Filter Topology

namespace FurrerMinMax

/-- Lemma 11 (arXiv:1004.1386v2, p. 15). For `ρ_AB ∈ S(H_A ⊗ H_B)` and projected states `ρ^k_AB`
relative to a generator: `Λ(ρ_AB|B) = lim_{k→∞} Λ(ρ^k_AB|B)` in `[0, ∞]` (B4), and the infimum in
Eq. (6) is attained if `Λ(ρ_AB|B)` is finite: some `σ̃_B ∈ τ₁⁺(H_B)` has `id_A ⊗ σ̃_B ≥ ρ_AB` and
`tr σ̃_B = Λ(ρ_AB|B)`. -/
theorem lemma_11 {α β : Type*} [Countable α] [Countable β] (ρ : Op (α × β)) (hρ : IsState ρ)
    (PA : ℕ → Op α) (PB : ℕ → Op β) (hG : IsGenerator PA PB) :
    Tendsto (fun k => LamB (projState PA PB ρ k)) atTop (𝓝 (LamB ρ)) ∧
    (LamB ρ ≠ ⊤ →
      ∃ σ' : Op β, IsPosTC σ' ∧ ρ ≤ kron (1 : Op α) σ' ∧ trPos σ' = LamB ρ) := by sorry

end FurrerMinMax

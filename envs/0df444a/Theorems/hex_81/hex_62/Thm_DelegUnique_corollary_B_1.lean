-- Prove2me | Theorems.hex_81.hex_62.Thm_DelegUnique_corollary_B_1
-- name    : DelegUnique.corollary_B_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:57:47.034619+00:00
-- url     : https://prove2.me/theorems/8162dc0c-7f20-5c37-90ba-b9ac841dfb63
-- title:
--   Corollary B.1 — strict complementarity for a unique maximin strategy of player 1
-- statement:
--   In a zero-sum game with finite pure-strategy sets $S_1, S_2$, payoffs $\pi_1 = -\pi_2 = \pi$ and value $V$, if player 1 has a unique maximin strategy $\sigma_1$, then player 2 has a maximin strategy $\sigma_2$ with $\mathrm{supp}(\sigma_2) = \{s_2 : \pi_1(\sigma_1, s_2) = V\}$ and $\pi_1(s_1, \sigma_2) < V$ for every $s_1 \notin \mathrm{supp}(\sigma_1)$.
--
--   Differences from the source:
--   - encoding: V, the value of G → a hypothesis IsZeroSumValue π V: player 1 guarantees ≥ V and player 2 holds player 1 to ≤ V; reason: this property determines the value, which exists by the minimax theorem
--   - encoding: supp(σ), s₁ ∉ supp(σ₁) → {s | σ s ≠ 0}, σ₁ s₁ = 0; reason: the same sets
-- source:
--   Fedor Sandomirskiy and Ben Wincelberg, Delegation in Strategic Environments and Equilibrium Uniqueness, arXiv:2602.21470v1, Corollary B.1, p. 37

import Mathlib
import Definitions.hex_34.hex_b9.Def_DelegUnique_IsZeroSumValue

namespace DelegUnique

/-- **Corollary B.1** (arXiv:2602.21470v1, p. 37). In a zero-sum game with finite pure-strategy
sets, payoffs `π₁ = −π₂ = π` and value `V`, if player 1 has a unique maximin strategy `σ₁`, then
player 2 has a maximin strategy `σ₂` with `supp(σ₂) = {s₂ : π₁(σ₁, s₂) = V}` and
`π₁(s₁, σ₂) < V` for every `s₁ ∉ supp(σ₁)`. -/
theorem corollary_B_1 {S₁ S₂ : Type*} [Fintype S₁] [Fintype S₂] (π : S₁ → S₂ → ℝ) (V : ℝ)
    (hV : IsZeroSumValue π V) (σ₁ : S₁ → ℝ) (hσ₁ : IsMaximin₁ π V σ₁)
    (huniq : ∀ σ : S₁ → ℝ, IsMaximin₁ π V σ → σ = σ₁) :
    ∃ σ₂ : S₂ → ℝ, IsMaximin₂ π V σ₂ ∧ {s₂ | σ₂ s₂ ≠ 0} = {s₂ | payoffRow π σ₁ s₂ = V} ∧
      ∀ s₁, σ₁ s₁ = 0 → payoffCol π s₁ σ₂ < V := by sorry

end DelegUnique

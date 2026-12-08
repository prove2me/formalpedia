-- Prove2me | Theorems.hex_d8.hex_d4.Thm_FurrerMinMax_lemma_2
-- name    : FurrerMinMax.lemma_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:08:20.352295+00:00
-- url     : https://prove2.me/theorems/d8d4e7e0-da11-51a0-ac03-4043631daa98
-- title:
--   Lemma 2: $H^\varepsilon_{\min}(\rho_{AB}|B)\ge H^{t\varepsilon}_{\min}(\hat\rho^k_{AB}|B)$ for all large $k$ (corrected: $k\to\infty$)
-- statement:
--   Let $\rho_{AB}\in\mathcal S(H_A\otimes H_B)$ (separable spaces) and let $\hat\rho^k_{AB}$ be its normalized projected states relative to a generator $(P^A_k,P^B_k)$. For every $\varepsilon>0$ and every fixed $0<t<1$ there is $k_0\in\mathbb N$ such that
--   $$H^\varepsilon_{\min}(\rho_{AB}|B)\ge H^{t\varepsilon}_{\min}(\hat\rho^k_{AB}|B)\qquad\text{for all }k\ge k_0.\qquad(46)$$
--
--   Differences from the source:
--   - encoding: separable Hilbert spaces H_A, H_B, … and their tensor products → ℓ²(α), ℓ²(β), … over countable (finite or countably infinite) index types; H_A ⊗ H_B = ℓ²(α × β), regroupings of factors = regroupings of index types; reason: every separable Hilbert space is unitarily equivalent to ℓ²(ι) for a countable ι, and all quantities involved are unitarily invariant; finite dimensions are included
--   - encoding: entropies in [−∞, +∞], Λ in [0, ∞], limits in the extended reals → EReal-valued entropies, ℝ≥0∞-valued Λ, trace and trace norm, limits as Filter.Tendsto; reason: Lean convention; same values, ±∞ represented by ⊥/⊤
--   - correction: convergence in the weak/strong operator topology defined with lim_{k→0} (p. 3) → limits as k → ∞ (WOTTendsto, SOTTendsto use Filter.atTop); reason: typo: the sequences are indexed by k ∈ ℕ, p. 4 says "as k → ∞" and Proposition 1 writes lim_{k→∞}; a limit k → 0 of a sequence is meaningless
--   - encoding: ε (Definition 5) → 0 < ε, no upper bound; reason: as in Definition 5; the lemma is stated "for any ε" implicitly through Definition 5
--   - encoding: ρ̂^k = ρ^k / tr ρ^k (defined for all large k) → (tr ρ^k)⁻¹ • ρ^k with 0⁻¹ = 0; reason: the conclusion is only asserted for k ≥ k₀, and k₀ may be taken large enough that tr ρ^k ≠ 0
-- source:
--   arXiv:1004.1386v2, Lemma 2, p. 11

import Mathlib
import Definitions.hex_1e.hex_08.Def_FurrerMinMax_Smooth

set_option autoImplicit false

open scoped ENNReal InnerProductSpace
open Filter Topology

namespace FurrerMinMax

/-- Lemma 2 (arXiv:1004.1386v2, p. 11). Let `ρ_AB ∈ S(H_A ⊗ H_B)` and `ρ̂^k_AB` its normalized projected
states relative to a generator `(P_k^A, P_k^B)`. For every `ε > 0` and every fixed `0 < t < 1` there
is `k₀` with `H^ε_min(ρ_AB|B) ≥ H^{tε}_min(ρ̂^k_AB|B)` for all `k ≥ k₀`. -/
theorem lemma_2 {α β : Type*} [Countable α] [Countable β] (ρ : Op (α × β)) (hρ : IsState ρ)
    (PA : ℕ → Op α) (PB : ℕ → Op β) (hG : IsGenerator PA PB) (ε : ℝ) (hε : 0 < ε) (t : ℝ)
    (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀,
      HminSmooth (t * ε) (normalize (projState PA PB ρ k)) ≤ HminSmooth ε ρ := by sorry

end FurrerMinMax

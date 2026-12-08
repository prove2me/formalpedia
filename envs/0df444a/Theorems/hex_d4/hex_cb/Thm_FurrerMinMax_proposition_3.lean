-- Prove2me | Theorems.hex_d4.hex_cb.Thm_FurrerMinMax_proposition_3
-- name    : FurrerMinMax.proposition_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:08:20.507483+00:00
-- url     : https://prove2.me/theorems/d4cb265b-a315-56c4-aa2a-035c87221f84
-- title:
--   Proposition 3: data processing $H_{\min}(\rho_{ABC}|BC)\le H_{\min}(\rho_{AB}|B)$, $H_{\max}(\rho_{ABC}|BC)\le H_{\max}(\rho_{AB}|B)$ (corrected: $\tau^+$ read as $\tau_1^+$)
-- statement:
--   Let $\rho_{ABC}\in\tau_1^+(H_A\otimes H_B\otimes H_C)$ for separable (nonzero) Hilbert spaces $H_A,H_B,H_C$ and $\rho_{AB}=\operatorname{tr}_C\rho_{ABC}$. Then $H_{\min}(\rho_{ABC}|BC)\le H_{\min}(\rho_{AB}|B)$ (16) and $H_{\max}(\rho_{ABC}|BC)\le H_{\max}(\rho_{AB}|B)$ (17).
--
--   Differences from the source:
--   - encoding: separable Hilbert spaces H_A, H_B, … and their tensor products → ℓ²(α), ℓ²(β), … over countable (finite or countably infinite) index types; H_A ⊗ H_B = ℓ²(α × β), regroupings of factors = regroupings of index types; reason: every separable Hilbert space is unitarily equivalent to ℓ²(ι) for a countable ι, and all quantities involved are unitarily invariant; finite dimensions are included
--   - encoding: entropies in [−∞, +∞], Λ in [0, ∞], limits in the extended reals → EReal-valued entropies, ℝ≥0∞-valued Λ, trace and trace norm, limits as Filter.Tendsto; reason: Lean convention; same values, ±∞ represented by ⊥/⊤
--   - encoding: H_max(ρ_AB|B) = −H_min(ρ_AC|C) for a purification ρ_ABC of ρ_AB (Eq. (3)) → supremum of −H_min(ρ_AC|C) over all purifications into the fixed ancilla H_C = ℓ²(α × β); reason: the value does not depend on the purification (p. 3), and this ancilla holds a purification of every operator in τ₁⁺(H_A ⊗ H_B), so the supremum is the paper's value
--   - encoding: separable Hilbert spaces (possibly the zero space) → nonzero spaces: the index types are Nonempty; reason: on the zero space S(H) = ∅ and the supremum (2) is empty, so the paper's quantities degenerate; only the zero space is excluded
--   - correction: ρ_ABC ∈ τ⁺(H_A ⊗ H_B ⊗ H_C) (p. 5) → ρ_ABC ∈ τ₁⁺(H_A ⊗ H_B ⊗ H_C); reason: typo: τ⁺ is not defined in the paper; Definition 1 and every entropy are defined on τ₁⁺ (p. 3), and Proposition 7's proof applies (16) to elements of S_≤ ⊆ τ₁⁺
-- source:
--   arXiv:1004.1386v2, Proposition 3, p. 5

import Mathlib
import Definitions.hex_1e.hex_08.Def_FurrerMinMax_Smooth

set_option autoImplicit false

open scoped ENNReal InnerProductSpace
open Filter Topology

namespace FurrerMinMax

/-- Proposition 3 (arXiv:1004.1386v2, p. 5), data processing. For `ρ_ABC ∈ τ₁⁺(H_A ⊗ H_B ⊗ H_C)` on
separable (nonzero) Hilbert spaces and `ρ_AB = tr_C ρ_ABC`:
`H_min(ρ_ABC|BC) ≤ H_min(ρ_AB|B)` (16) and `H_max(ρ_ABC|BC) ≤ H_max(ρ_AB|B)` (17). -/
theorem proposition_3 {α β γ : Type*} [Countable α] [Countable β] [Countable γ] [Nonempty α]
    [Nonempty β] [Nonempty γ] (ρ : Op (α × (β × γ))) (hρ : IsPosTC ρ) :
    HminB ρ ≤ HminB (ptrC3 ρ) ∧ Hmax ρ ≤ Hmax (ptrC3 ρ) := by sorry

end FurrerMinMax

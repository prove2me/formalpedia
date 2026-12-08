-- Prove2me | Theorems.hex_49.hex_22.Thm_FurrerMinMax_proposition_7
-- name    : FurrerMinMax.proposition_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:08:10.974261+00:00
-- url     : https://prove2.me/theorems/4922bd1f-1740-5471-8ec3-0b3b0c085e96
-- title:
--   Proposition 7: data processing for the smooth min- and max-entropy
-- statement:
--   For every $\varepsilon>0$ and every $\rho_{ABC}\in\mathcal S_\le(H_A\otimes H_B\otimes H_C)$ (separable, nonzero spaces), with $\rho_{AB}=\operatorname{tr}_C\rho_{ABC}$:
--   $$H^\varepsilon_{\min}(\rho_{ABC}|BC)\le H^\varepsilon_{\min}(\rho_{AB}|B),\qquad H^\varepsilon_{\max}(\rho_{ABC}|BC)\le H^\varepsilon_{\max}(\rho_{AB}|B).$$
--
--   Differences from the source:
--   - encoding: separable Hilbert spaces H_A, H_B, … and their tensor products → ℓ²(α), ℓ²(β), … over countable (finite or countably infinite) index types; H_A ⊗ H_B = ℓ²(α × β), regroupings of factors = regroupings of index types; reason: every separable Hilbert space is unitarily equivalent to ℓ²(ι) for a countable ι, and all quantities involved are unitarily invariant; finite dimensions are included
--   - encoding: entropies in [−∞, +∞], Λ in [0, ∞], limits in the extended reals → EReal-valued entropies, ℝ≥0∞-valued Λ, trace and trace norm, limits as Filter.Tendsto; reason: Lean convention; same values, ±∞ represented by ⊥/⊤
--   - encoding: H_max(ρ_AB|B) = −H_min(ρ_AC|C) for a purification ρ_ABC of ρ_AB (Eq. (3)) → supremum of −H_min(ρ_AC|C) over all purifications into the fixed ancilla H_C = ℓ²(α × β); reason: the value does not depend on the purification (p. 3), and this ancilla holds a purification of every operator in τ₁⁺(H_A ⊗ H_B), so the supremum is the paper's value
--   - encoding: separable Hilbert spaces (possibly the zero space) → nonzero spaces: the index types are Nonempty; reason: on the zero space S(H) = ∅ and the supremum (2) is empty, so the paper's quantities degenerate; only the zero space is excluded
--   - encoding: ε (Definition 5) → 0 < ε, no upper bound; reason: as in Definition 5
-- source:
--   arXiv:1004.1386v2, Proposition 7, p. 10

import Mathlib
import Definitions.hex_1e.hex_08.Def_FurrerMinMax_Smooth

set_option autoImplicit false

open scoped ENNReal InnerProductSpace
open Filter Topology

namespace FurrerMinMax

/-- Proposition 7 (arXiv:1004.1386v2, p. 10), data processing for the smooth entropies. For every
`ε > 0` and `ρ_ABC ∈ S_≤(H_A ⊗ H_B ⊗ H_C)` (separable, nonzero spaces), with `ρ_AB = tr_C ρ_ABC`:
`H^ε_min(ρ_ABC|BC) ≤ H^ε_min(ρ_AB|B)` and `H^ε_max(ρ_ABC|BC) ≤ H^ε_max(ρ_AB|B)`. -/
theorem proposition_7 {α β γ : Type*} [Countable α] [Countable β] [Countable γ] [Nonempty α]
    [Nonempty β] [Nonempty γ] (ε : ℝ) (hε : 0 < ε) (ρ : Op (α × (β × γ)))
    (hρ : IsSubState ρ) :
    HminSmooth ε ρ ≤ HminSmooth ε (ptrC3 ρ) ∧ HmaxSmooth ε ρ ≤ HmaxSmooth ε (ptrC3 ρ) := by sorry

end FurrerMinMax

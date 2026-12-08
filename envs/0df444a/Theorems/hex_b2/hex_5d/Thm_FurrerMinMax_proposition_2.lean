-- Prove2me | Theorems.hex_b2.hex_5d.Thm_FurrerMinMax_proposition_2
-- name    : FurrerMinMax.proposition_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:08:07.994353+00:00
-- url     : https://prove2.me/theorems/b25df232-fedb-5b3d-b41c-10839b542efc
-- title:
--   Proposition 2: additivity of $H_{\min}$ and $H_{\max}$ under tensor products (14), (15)
-- statement:
--   Let $\rho_{AB}\in\mathcal S(H_A\otimes H_B)$ and $\rho_{A'B'}\in\mathcal S(H_{A'}\otimes H_{B'})$ for separable $H_A,H_{A'},H_B,H_{B'}$, and regard $\rho_{AB}\otimes\rho_{A'B'}$ as a state on $H_{AA'}\otimes H_{BB'}$. Then
--   $$H_{\min}(\rho_{AB}\otimes\rho_{A'B'}|BB')=H_{\min}(\rho_{AB}|B)+H_{\min}(\rho_{A'B'}|B'),\qquad(14)$$
--   $$H_{\max}(\rho_{AB}\otimes\rho_{A'B'}|BB')=H_{\max}(\rho_{AB}|B)+H_{\max}(\rho_{A'B'}|B').\qquad(15)$$
--   Sums in $[-\infty,+\infty]$; for states $H_{\min}<+\infty$ and $H_{\max}>-\infty$ (Proposition 4), so no $\infty-\infty$ occurs.
--
--   Differences from the source:
--   - encoding: separable Hilbert spaces H_A, H_B, … and their tensor products → ℓ²(α), ℓ²(β), … over countable (finite or countably infinite) index types; H_A ⊗ H_B = ℓ²(α × β), regroupings of factors = regroupings of index types; reason: every separable Hilbert space is unitarily equivalent to ℓ²(ι) for a countable ι, and all quantities involved are unitarily invariant; finite dimensions are included
--   - encoding: entropies in [−∞, +∞], Λ in [0, ∞], limits in the extended reals → EReal-valued entropies, ℝ≥0∞-valued Λ, trace and trace norm, limits as Filter.Tendsto; reason: Lean convention; same values, ±∞ represented by ⊥/⊤
--   - encoding: H_max(ρ_AB|B) = −H_min(ρ_AC|C) for a purification ρ_ABC of ρ_AB (Eq. (3)) → supremum of −H_min(ρ_AC|C) over all purifications into the fixed ancilla H_C = ℓ²(α × β); reason: the value does not depend on the purification (p. 3), and this ancilla holds a purification of every operator in τ₁⁺(H_A ⊗ H_B), so the supremum is the paper's value
-- source:
--   arXiv:1004.1386v2, Proposition 2, p. 4

import Mathlib
import Definitions.hex_1e.hex_08.Def_FurrerMinMax_Smooth

set_option autoImplicit false

open scoped ENNReal InnerProductSpace
open Filter Topology

namespace FurrerMinMax

/-- Proposition 2 (arXiv:1004.1386v2, p. 4), additivity. For states `ρ_AB ∈ S(H_A ⊗ H_B)` and
`ρ_A'B' ∈ S(H_A' ⊗ H_B')` on separable Hilbert spaces, with `ρ_AB ⊗ ρ_A'B'` regarded as a state on
`H_{AA'} ⊗ H_{BB'}`:
`H_min(ρ_AB ⊗ ρ_A'B'|BB') = H_min(ρ_AB|B) + H_min(ρ_A'B'|B')` (14) and
`H_max(ρ_AB ⊗ ρ_A'B'|BB') = H_max(ρ_AB|B) + H_max(ρ_A'B'|B')` (15), in `[−∞, +∞]`. -/
theorem proposition_2 {α β α' β' : Type*} [Countable α] [Countable β] [Countable α']
    [Countable β'] (ρ : Op (α × β)) (hρ : IsState ρ) (ρ' : Op (α' × β')) (hρ' : IsState ρ') :
    HminB (tensorAB ρ ρ') = HminB ρ + HminB ρ' ∧
      Hmax (tensorAB ρ ρ') = Hmax ρ + Hmax ρ' := by sorry

end FurrerMinMax

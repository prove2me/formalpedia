-- Prove2me | Theorems.hex_84.hex_84.Thm_FurrerMinMax_proposition_5
-- name    : FurrerMinMax.proposition_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:07:36.768375+00:00
-- url     : https://prove2.me/theorems/84846015-a54d-5bf6-a85f-e54d365d7116
-- title:
--   Proposition 5: $d(\rho_{AB}|B)=2^{H_{\max}(\rho_{AB}|B)}$ for finite-dimensional $A$ and separable $B$
-- statement:
--   Let $H_A$ be finite-dimensional ($d_A=\dim H_A\ge1$) and $H_B$ a (nonzero) separable Hilbert space. For every $\rho_{AB}\in\tau_1^+(H_A\otimes H_B)$ (positive trace class, not necessarily normalized),
--   $$d(\rho_{AB}|B)=2^{H_{\max}(\rho_{AB}|B)},\qquad(25)$$
--   where $d(\rho_{AB}|B)=\sup_{\sigma_B\in\mathcal S(H_B)}d_A\,F(\rho_{AB},\tau_A\otimes\sigma_B)^2$, $F(\rho,\sigma)=\|\sqrt\rho\sqrt\sigma\|_1$, $\tau_A=\mathrm{id}_A/d_A$, and $2^{-\infty}=0$, $2^{+\infty}=+\infty$.
--
--   Differences from the source:
--   - encoding: separable Hilbert spaces H_A, H_B, … and their tensor products → ℓ²(α), ℓ²(β), … over countable (finite or countably infinite) index types; H_A ⊗ H_B = ℓ²(α × β), regroupings of factors = regroupings of index types; reason: every separable Hilbert space is unitarily equivalent to ℓ²(ι) for a countable ι, and all quantities involved are unitarily invariant; finite dimensions are included
--   - encoding: entropies in [−∞, +∞], Λ in [0, ∞], limits in the extended reals → EReal-valued entropies, ℝ≥0∞-valued Λ, trace and trace norm, limits as Filter.Tendsto; reason: Lean convention; same values, ±∞ represented by ⊥/⊤
--   - encoding: H_max(ρ_AB|B) = −H_min(ρ_AC|C) for a purification ρ_ABC of ρ_AB (Eq. (3)) → supremum of −H_min(ρ_AC|C) over all purifications into the fixed ancilla H_C = ℓ²(α × β); reason: the value does not depend on the purification (p. 3), and this ancilla holds a purification of every operator in τ₁⁺(H_A ⊗ H_B), so the supremum is the paper's value
--   - encoding: H_A finite-dimensional, H_B separable → [Fintype α] [Nonempty α], [Countable β] [Nonempty β]; reason: d_A ≥ 1 is needed for τ_A = id_A/d_A; H_B = 0 has no states, so (24) is an empty supremum; only zero spaces are excluded
-- source:
--   arXiv:1004.1386v2, Proposition 5, p. 7

import Mathlib
import Definitions.hex_95.hex_47.Def_FurrerMinMax_Operational

set_option autoImplicit false

open scoped ENNReal InnerProductSpace
open Filter Topology

namespace FurrerMinMax

/-- Proposition 5 (arXiv:1004.1386v2, p. 7), max-entropy as decoupling accuracy. Let `H_A` be
finite-dimensional (`d_A ≥ 1`) and `H_B` separable (nonzero). For every `ρ_AB ∈ τ₁⁺(H_A ⊗ H_B)`:
`d(ρ_AB|B) = 2^{H_max(ρ_AB|B)}` (25), with `2^{−∞} = 0`, `2^{+∞} = +∞`. -/
theorem proposition_5 {α β : Type*} [Fintype α] [Nonempty α] [Countable β] [Nonempty β]
    (ρ : Op (α × β)) (hρ : IsPosTC ρ) :
    decoupling ρ = exp2 (Hmax ρ) := by sorry

end FurrerMinMax

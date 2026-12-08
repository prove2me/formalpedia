-- Prove2me | Theorems.hex_a1.hex_d3.Thm_FurrerMinMax_eq_43
-- name    : FurrerMinMax.eq_43
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:08:21.382275+00:00
-- url     : https://prove2.me/theorems/a1d32a8c-cb8b-59b7-af5e-4c6c075755ba
-- title:
--   Eq. (43): $H_{\min}(\rho_{AB}|B)\le H(\rho_{AB}|B)\le H_{\max}(\rho_{AB}|B)$ when $H(\rho_A)<\infty$
-- statement:
--   For every state $\rho_{AB}\in\mathcal S(H_A\otimes H_B)$ on separable Hilbert spaces with $H(\rho_A)<\infty$,
--   $$H_{\min}(\rho_{AB}|B)\le H(\rho_{AB}|B)\le H_{\max}(\rho_{AB}|B),\qquad(43)$$
--   where $H(\rho_{AB}|B)=H(\rho_A)-H(\rho_{AB}\|\rho_A\otimes\rho_B)$ is the conditional von Neumann entropy (41).
--
--   Differences from the source:
--   - encoding: separable Hilbert spaces H_A, H_B, … and their tensor products → ℓ²(α), ℓ²(β), … over countable (finite or countably infinite) index types; H_A ⊗ H_B = ℓ²(α × β), regroupings of factors = regroupings of index types; reason: every separable Hilbert space is unitarily equivalent to ℓ²(ι) for a countable ι, and all quantities involved are unitarily invariant; finite dimensions are included
--   - encoding: entropies in [−∞, +∞], Λ in [0, ∞], limits in the extended reals → EReal-valued entropies, ℝ≥0∞-valued Λ, trace and trace norm, limits as Filter.Tendsto; reason: Lean convention; same values, ±∞ represented by ⊥/⊤
--   - encoding: H_max(ρ_AB|B) = −H_min(ρ_AC|C) for a purification ρ_ABC of ρ_AB (Eq. (3)) → supremum of −H_min(ρ_AC|C) over all purifications into the fixed ancilla H_C = ℓ²(α × β); reason: the value does not depend on the purification (p. 3), and this ancilla holds a purification of every operator in τ₁⁺(H_A ⊗ H_B), so the supremum is the paper's value
--   - reading: relative entropy (40) with binary logarithms, Σ_{jk} |⟨a_j|b_k⟩|²(a_j log a_j − a_j log b_k + b_k − a_j) → Lindblad's formula in bits, (1/ln 2) Σ_{jk} |⟨a_j|b_k⟩|²(a_j ln a_j − a_j ln b_k + b_k − a_j) ∈ [0, ∞]; reason: with log₂ the summands can be negative (a = 1, b = 1.5), so the printed infinite double sum is not obviously defined; the two expressions differ by (1 − 1/ln 2)(tr σ − tr ρ), which is 0 for H(ρ_AB‖ρ_A ⊗ ρ_B) in (41) (equal traces), the only use in the paper
--   - encoding: H(ρ_AB|B) = H(ρ_A) − H(ρ_AB‖ρ_A ⊗ ρ_B) for H(ρ_A) < ∞ (41) → condEnt ρ = vnEnt(tr_B ρ) − relEnt(ρ, tr_B ρ ⊗ tr_A ρ) in EReal, the entropies computed from (any) eigen-decompositions; reason: same quantity; used only under H(ρ_A) < ∞
-- source:
--   arXiv:1004.1386v2, Eq., p. 11

import Mathlib
import Definitions.hex_1e.hex_08.Def_FurrerMinMax_Smooth

set_option autoImplicit false

open scoped ENNReal InnerProductSpace
open Filter Topology

namespace FurrerMinMax

/-- Eq. (43) in infinite dimensions (arXiv:1004.1386v2, p. 11). For every state `ρ_AB ∈ S(H_A ⊗ H_B)`
with `H(ρ_A) < ∞`: `H_min(ρ_AB|B) ≤ H(ρ_AB|B) ≤ H_max(ρ_AB|B)`, `H(ρ_AB|B)` the conditional von
Neumann entropy (41). -/
theorem eq_43 {α β : Type*} [Countable α] [Countable β] (ρ : Op (α × β)) (hρ : IsState ρ)
    (hfin : vnEnt (ptrR ρ) < ⊤) :
    HminB ρ ≤ condEnt ρ ∧ condEnt ρ ≤ Hmax ρ := by sorry

end FurrerMinMax

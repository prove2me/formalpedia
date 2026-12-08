-- Prove2me | Theorems.hex_d3.hex_4f.Thm_FurrerMinMax_proposition_4
-- name    : FurrerMinMax.proposition_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:06:37.918419+00:00
-- url     : https://prove2.me/theorems/d34ffc5d-8189-5697-8f41-be31416f461e
-- title:
--   Proposition 4: $-2\log\operatorname{tr}\sqrt{\rho_A}\le H_{\min}\le-\log\|\rho_A\|$ and $\log\|\rho_A\|\le H_{\max}\le2\log\operatorname{tr}\sqrt{\rho_A}$
-- statement:
--   For every state $\rho_{AB}\in\mathcal S(H_A\otimes H_B)$ on separable Hilbert spaces, with $\rho_A=\operatorname{tr}_B\rho_{AB}$, $\|\rho_A\|$ its operator norm and $\operatorname{tr}\sqrt{\rho_A}\in(0,+\infty]$:
--   $$-2\log\operatorname{tr}\sqrt{\rho_A}\le H_{\min}(\rho_{AB}|B)\le-\log\|\rho_A\|,\qquad(22)$$
--   $$\log\|\rho_A\|\le H_{\max}(\rho_{AB}|B)\le2\log\operatorname{tr}\sqrt{\rho_A}.\qquad(23)$$
--   Hence $H_{\min}(\rho_{AB}|B)$ and $H_{\max}(\rho_{AB}|B)$ are finite if $\sqrt{\rho_A}$ is trace class.
--
--   Differences from the source:
--   - encoding: separable Hilbert spaces H_A, H_B, … and their tensor products → ℓ²(α), ℓ²(β), … over countable (finite or countably infinite) index types; H_A ⊗ H_B = ℓ²(α × β), regroupings of factors = regroupings of index types; reason: every separable Hilbert space is unitarily equivalent to ℓ²(ι) for a countable ι, and all quantities involved are unitarily invariant; finite dimensions are included
--   - encoding: entropies in [−∞, +∞], Λ in [0, ∞], limits in the extended reals → EReal-valued entropies, ℝ≥0∞-valued Λ, trace and trace norm, limits as Filter.Tendsto; reason: Lean convention; same values, ±∞ represented by ⊥/⊤
--   - encoding: H_max(ρ_AB|B) = −H_min(ρ_AC|C) for a purification ρ_ABC of ρ_AB (Eq. (3)) → supremum of −H_min(ρ_AC|C) over all purifications into the fixed ancilla H_C = ℓ²(α × β); reason: the value does not depend on the purification (p. 3), and this ancilla holds a purification of every operator in τ₁⁺(H_A ⊗ H_B), so the supremum is the paper's value
-- source:
--   arXiv:1004.1386v2, Proposition 4, p. 6

import Mathlib
import Definitions.hex_79.hex_04.Def_FurrerMinMax_Entropies

set_option autoImplicit false

open scoped ENNReal InnerProductSpace
open Filter Topology

namespace FurrerMinMax

/-- Proposition 4 (arXiv:1004.1386v2, p. 6). For every state `ρ_AB ∈ S(H_A ⊗ H_B)`, with
`ρ_A = tr_B ρ_AB`, `‖ρ_A‖` its operator norm and `tr √ρ_A ∈ (0, +∞]`:
`−2 log tr √ρ_A ≤ H_min(ρ_AB|B) ≤ −log ‖ρ_A‖` (22) and
`log ‖ρ_A‖ ≤ H_max(ρ_AB|B) ≤ 2 log tr √ρ_A` (23); hence `H_min(ρ_AB|B)` and `H_max(ρ_AB|B)` are
finite if `√ρ_A` is trace class. -/
theorem proposition_4 {α β : Type*} [Countable α] [Countable β] (ρ : Op (α × β))
    (hρ : IsState ρ) :
    -((2 : EReal) * log2 (trPos (sqrtOp (ptrR ρ)))) ≤ HminB ρ ∧
    HminB ρ ≤ -log2 (ENNReal.ofReal ‖ptrR ρ‖) ∧
    log2 (ENNReal.ofReal ‖ptrR ρ‖) ≤ Hmax ρ ∧
    Hmax ρ ≤ (2 : EReal) * log2 (trPos (sqrtOp (ptrR ρ))) ∧
    (IsTraceClass (sqrtOp (ptrR ρ)) →
      HminB ρ ≠ ⊥ ∧ HminB ρ ≠ ⊤ ∧ Hmax ρ ≠ ⊥ ∧ Hmax ρ ≠ ⊤) := by sorry

end FurrerMinMax

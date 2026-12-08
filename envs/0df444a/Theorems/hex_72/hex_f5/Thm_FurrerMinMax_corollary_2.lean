-- Prove2me | Theorems.hex_72.hex_f5.Thm_FurrerMinMax_corollary_2
-- name    : FurrerMinMax.corollary_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:05:50.327655+00:00
-- url     : https://prove2.me/theorems/72f558a8-0a62-5eb5-b7fc-4a87da3e04ca
-- title:
--   Corollary 2: $\|P_k\rho P_k-\rho\|_1\to0$ for projectors $P_k\to\mathrm{id}$ strongly (corrected: $k\to\infty$)
-- statement:
--   Let $H$ be a separable Hilbert space. If $P_k$ is a sequence of (orthogonal) projectors on $H$ converging to the identity in the strong operator topology and $\rho\in\tau_1^+(H)$, then $\lim_{k\to\infty}\|P_k\rho P_k-\rho\|_1=0$.
--
--   Differences from the source:
--   - encoding: separable Hilbert spaces H_A, H_B, … and their tensor products → ℓ²(α), ℓ²(β), … over countable (finite or countably infinite) index types; H_A ⊗ H_B = ℓ²(α × β), regroupings of factors = regroupings of index types; reason: every separable Hilbert space is unitarily equivalent to ℓ²(ι) for a countable ι, and all quantities involved are unitarily invariant; finite dimensions are included
--   - correction: convergence in the weak/strong operator topology defined with lim_{k→0} (p. 3) → limits as k → ∞ (WOTTendsto, SOTTendsto use Filter.atTop); reason: typo: the sequences are indexed by k ∈ ℕ, p. 4 says "as k → ∞" and Proposition 1 writes lim_{k→∞}; a limit k → 0 of a sequence is meaningless
--   - encoding: entropies in [−∞, +∞], Λ in [0, ∞], limits in the extended reals → EReal-valued entropies, ℝ≥0∞-valued Λ, trace and trace norm, limits as Filter.Tendsto; reason: Lean convention; same values, ±∞ represented by ⊥/⊤
-- source:
--   arXiv:1004.1386v2, Corollary 2, p. 13

import Mathlib
import Definitions.hex_ab.hex_a1.Def_FurrerMinMax_Operators

set_option autoImplicit false

open scoped ENNReal InnerProductSpace
open Filter Topology

namespace FurrerMinMax

/-- Corollary 2 (arXiv:1004.1386v2, p. 13). If the projectors `P_k` converge to the identity in the strong
operator topology and `ρ ∈ τ₁⁺(H)`, then `‖P_k ρ P_k − ρ‖₁ → 0`. -/
theorem corollary_2 {ι : Type*} [Countable ι] (P : ℕ → Op ι) (hP : ∀ k, IsStarProjection (P k))
    (hconv : SOTTendsto P 1) (ρ : Op ι) (hρ : IsPosTC ρ) :
    Tendsto (fun k => traceNorm (P k * ρ * P k - ρ)) atTop (𝓝 0) := by sorry

end FurrerMinMax

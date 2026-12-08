-- Prove2me | Theorems.hex_91.hex_ea.Thm_FurrerMinMax_eq_39
-- name    : FurrerMinMax.eq_39
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:08:27.019101+00:00
-- url     : https://prove2.me/theorems/91ea8d67-0e36-512f-b62b-8cece9e04741
-- title:
--   Eq. (39): duality $H^\varepsilon_{\min}(\rho_{AB}|B)=-H^\varepsilon_{\max}(\rho_{AC}|C)$
-- statement:
--   For every $\varepsilon>0$, every $\rho_{AB}\in\mathcal S_\le(H_A\otimes H_B)$ and every purification $\rho_{ABC}=|\psi\rangle\langle\psi|$ of $\rho_{AB}$ on a separable ancilla $H_C$ (all spaces separable and nonzero), with $\rho_{AC}=\operatorname{tr}_B\rho_{ABC}$:
--   $$H^\varepsilon_{\min}(\rho_{AB}|B)=-H^\varepsilon_{\max}(\rho_{AC}|C).\qquad(39)$$
--
--   Differences from the source:
--   - encoding: separable Hilbert spaces H_A, H_B, … and their tensor products → ℓ²(α), ℓ²(β), … over countable (finite or countably infinite) index types; H_A ⊗ H_B = ℓ²(α × β), regroupings of factors = regroupings of index types; reason: every separable Hilbert space is unitarily equivalent to ℓ²(ι) for a countable ι, and all quantities involved are unitarily invariant; finite dimensions are included
--   - encoding: entropies in [−∞, +∞], Λ in [0, ∞], limits in the extended reals → EReal-valued entropies, ℝ≥0∞-valued Λ, trace and trace norm, limits as Filter.Tendsto; reason: Lean convention; same values, ±∞ represented by ⊥/⊤
--   - encoding: H_max(ρ_AB|B) = −H_min(ρ_AC|C) for a purification ρ_ABC of ρ_AB (Eq. (3)) → supremum of −H_min(ρ_AC|C) over all purifications into the fixed ancilla H_C = ℓ²(α × β); reason: the value does not depend on the purification (p. 3), and this ancilla holds a purification of every operator in τ₁⁺(H_A ⊗ H_B), so the supremum is the paper's value
--   - encoding: separable Hilbert spaces (possibly the zero space) → nonzero spaces: the index types are Nonempty; reason: on the zero space S(H) = ∅ and the supremum (2) is empty, so the paper's quantities degenerate; only the zero space is excluded
--   - generalization: "for all states ρ_AB on H_A ⊗ H_B" (normalized, S(H)) → every ρ_AB ∈ S_≤(H_A ⊗ H_B) (subnormalized allowed); reason: the smooth entropies of Definition 5 are defined on S_≤ (p. 9), the proof of Proposition 7 (p. 10) applies (39) to a subnormalized ρ_ABC, and the cited finite-dimensional proof [24] is for S_≤; restricted to trace-one ρ_AB it is exactly the printed claim
--   - encoding: ε > 0 (Definition 5) → 0 < ε, no upper bound; reason: as in Definition 5
-- source:
--   arXiv:1004.1386v2, Eq., p. 10

import Mathlib
import Definitions.hex_1e.hex_08.Def_FurrerMinMax_Smooth

set_option autoImplicit false

open scoped ENNReal InnerProductSpace
open Filter Topology

namespace FurrerMinMax

/-- Eq. (39) (arXiv:1004.1386v2, p. 10), duality of the smooth entropies. For every `ε > 0`, every
`ρ_AB ∈ S_≤(H_A ⊗ H_B)` and every purification `ρ_ABC = |ψ⟩⟨ψ|` of `ρ_AB` on a separable ancilla
`H_C` (all spaces nonzero): `H^ε_min(ρ_AB|B) = −H^ε_max(ρ_AC|C)`, `ρ_AC = tr_B ρ_ABC`. -/
theorem eq_39 {α β γ : Type*} [Countable α] [Countable β] [Countable γ] [Nonempty α]
    [Nonempty β] [Nonempty γ] (ε : ℝ) (hε : 0 < ε) (ρ : Op (α × β)) (hρ : IsSubState ρ)
    (ψ : Hil ((α × β) × γ)) (hψ : IsPurification ψ ρ) :
    HminSmooth ε ρ = -HmaxSmooth ε (margAC (ketbra ψ)) := by sorry

end FurrerMinMax

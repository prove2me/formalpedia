-- Prove2me | Theorems.hex_a5.hex_ca.Thm_FurrerMinMax_proposition_6
-- name    : FurrerMinMax.proposition_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:07:37.836252+00:00
-- url     : https://prove2.me/theorems/a5ca3980-be6f-576c-8248-2b52bd3bcd62
-- title:
--   Proposition 6: $q(\rho_{AB}|B)=2^{-H_{\min}(\rho_{AB}|B)}$ for finite-dimensional $A$ and separable $B$
-- statement:
--   Let $H_A$ be finite-dimensional ($d_A=\dim H_A\ge1$) and $H_B$ separable. Let $\{a_k\}_{k=1}^{d_A}$ be any orthonormal basis of $H_A$ and $\{b_k\}_{k=1}^{d_A}$ any orthonormal system in $H_B$ (such a system exists iff $\dim H_A\le\dim H_B$), $|\Psi_{AB}\rangle=d_A^{-1/2}\sum_k|a_k\rangle|b_k\rangle$ (27), and $q(\rho_{AB}|B)=\sup_{\mathcal E\in\mathrm{TPCPM}(H_B,H_B)}d_A\,F((\mathcal I_A\otimes\mathcal E)\rho_{AB},|\Psi_{AB}\rangle\langle\Psi_{AB}|)^2$ (28). Then for every $\rho_{AB}\in\mathcal S(H_A\otimes H_B)$:
--   $$q(\rho_{AB}|B)=2^{-H_{\min}(\rho_{AB}|B)}.\qquad(30)$$
--
--   Differences from the source:
--   - encoding: separable Hilbert spaces H_A, H_B, … and their tensor products → ℓ²(α), ℓ²(β), … over countable (finite or countably infinite) index types; H_A ⊗ H_B = ℓ²(α × β), regroupings of factors = regroupings of index types; reason: every separable Hilbert space is unitarily equivalent to ℓ²(ι) for a countable ι, and all quantities involved are unitarily invariant; finite dimensions are included
--   - encoding: entropies in [−∞, +∞], Λ in [0, ∞], limits in the extended reals → EReal-valued entropies, ℝ≥0∞-valued Λ, trace and trace norm, limits as Filter.Tendsto; reason: Lean convention; same values, ±∞ represented by ⊥/⊤
--   - encoding: q(ρ_AB|B) for "an arbitrary" maximally entangled |Ψ_AB⟩, under the standing assumption dim H_A ≤ dim H_B (Definition 4) → the identity for every orthonormal basis {a_k} of H_A and every orthonormal system {b_k} of H_B; reason: the paper notes q is independent of the choice (p. 8); an orthonormal system {b_k} of d_A vectors exists exactly when dim H_A ≤ dim H_B, so the standing assumption is carried by the hypothesis hb
--   - encoding: H_A finite-dimensional → [Fintype α]; reason: a finite index type is a finite-dimensional ℓ²; d_A ≥ 1 (needed for d_A^{−1/2} in (27)) follows from the hypothesis that ρ_AB is a state, so no separate nonemptiness hypothesis is stated
-- source:
--   arXiv:1004.1386v2, Proposition 6, p. 8

import Mathlib
import Definitions.hex_95.hex_47.Def_FurrerMinMax_Operational

set_option autoImplicit false

open scoped ENNReal InnerProductSpace
open Filter Topology

namespace FurrerMinMax

/-- Proposition 6 (arXiv:1004.1386v2, p. 8), min-entropy as maximum achievable quantum correlation.
Let `H_A` be finite-dimensional (`d_A ≥ 1`) and `H_B` separable. For every orthonormal basis
`{a_k}` of `H_A` and every orthonormal system `{b_k}` in `H_B` (which exists iff
`dim H_A ≤ dim H_B`), defining `|Ψ_AB⟩ = d_A^{−1/2} Σ_k |a_k⟩|b_k⟩` (27), and for every
`ρ_AB ∈ S(H_A ⊗ H_B)`: `q(ρ_AB|B) = 2^{−H_min(ρ_AB|B)}` (30). -/
theorem proposition_6 {α β : Type*} [Fintype α] [Countable β]
    (a : α → Hil α) (ha : Orthonormal ℂ a) (b : α → Hil β) (hb : Orthonormal ℂ b)
    (ρ : Op (α × β)) (hρ : IsState ρ) :
    qCorr a b ρ = exp2 (-HminB ρ) := by sorry

end FurrerMinMax

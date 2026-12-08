-- Prove2me | Theorems.hex_4f.hex_16.Thm_CollectivityEntanglement_corollary_18
-- name    : CollectivityEntanglement.corollary_18
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:37:17.029944+00:00
-- url     : https://prove2.me/theorems/4f161848-9eec-55c2-ad7f-43bae1e1e5e3
-- title:
--   Corollary 18 — polylogarithmic bound without exact divisibility (bounded-ratio padding)
-- statement:
--   Let the microscopic side length be an arbitrary integer L (open or periodic). Associate to A the union of its unit lattice cells and suppose that for every 1 ≤ r ≤ L its boundary can be covered by at most C_A(L/r)^{Dθ} axis-aligned cubes of side r, fixed 0 ≤ θ < 1 and C_A. If D/2 < α < (D+1)/2 and θ < 2β, the polylogarithmic entropy bound of Theorem 2 holds without an exact-divisibility assumption on the original box. In particular finite-face regular boundaries are covered with θ = (D−1)/D.
--
--   Differences from the source:
--   - reading: "identifying A with the union of its unit lattice cells, its boundary can be covered by at most C_A(ℓ_Λ/r)^{D−1} axis-aligned cubes of side r for every 1 ≤ r ≤ ℓ_Λ" (periodic covering convention for periodic boundaries) → cells x + [0,1]^D ⊆ ℝ^D (for periodic boundaries with all ℓℤ^D-translates); boundary = topological frontier in ℝ^D; covered by at most N closed cubes c + [0,r]^D with real corners (periodic: with their ℓℤ^D-translates); r ranges over the integers 1 ≤ r ≤ ℓ; reason: the paper does not fix the cell or the cube convention; centred cells change C_A only by a dimension factor; the hierarchy blocks have integer sides, which is the only use of r in the proof (Eq. (S.643))
--   - reading: ḡ := g₀ + Jγ₀ of the given H (Eq. (S.10)) and ∆ the gap of H, both fixed independently of n → ḡ any fixed upper bound on g₀ + Jγ₀ (‖h_i‖ + J n^{−β}Σ_{j≠i′}µ_{i′j}r_{i′j}^{−α} ≤ ḡ for all i, i′) and ∆ any fixed lower bound on the gap (H − E₀ ≥ ∆(1 − |Ω⟩⟨Ω|)); reason: Supplementary Note 1 A fixes ḡ and "the gap lower bound ∆" independently of n; the exact values are admissible choices, so the reading specializes to the printed statement
--   - encoding: coupling constant J (positive, fixed) → 0 ≤ J; reason: nondegeneracy condition: for J < 0 the Kac bound (S.7) cannot hold for n ≥ 2, so no instance is excluded
--   - encoding: for all sufficiently large n → ∃ n₀ quantified before the boundary condition, the side ℓ, the Hamiltonian and the cut, with the bound for every n = ℓ^D ≥ n₀; reason: the paper states that n₀ depends only on the fixed parameters (p. 3, PDF 18); same instances
--   - reading: "the polylogarithmic entropy bound of Theorem 2 holds" → ∃ C, a independent of n with S_A ≤ C[log(en)]^a for all n ≥ n₀; reason: the constants for the padded box are those of Theorem 2 with modified C_A, J, µ₀ (Eq. (S.641)), which the paper does not compute
--   - reading: "finite-face regular boundaries are covered with θ = (D−1)/D" → for every N there is C_A such that a cut whose cell-union boundary lies in at most N axis-aligned (D−1)-dimensional rectangles of extent ≤ L satisfies the covering hypothesis with θ = (D−1)/D; reason: the paper gives no definition of a finite-face boundary; this is the natural one (Eq. (S.559))
-- source:
--   D. Kim, T. Kuwahara, Collectivity limits quantum entanglement, arXiv:2609.36113v2, Supplementary Corollary 18, p. 68 (PDF 83)

import Mathlib
import Definitions.hex_89.hex_f5.Def_CollectivityEntanglement_Induction

set_option autoImplicit false

open scoped BigOperators Matrix

namespace CollectivityEntanglement

open Classical

/-- Corollary 18 (Supplementary p. 68, PDF 83). Let the microscopic side length be an arbitrary
integer `L` (open or periodic boundaries). Associate to `A` the union of its unit lattice cells and
suppose that, for every `1 ≤ r ≤ L`, its boundary can be covered by at most `C_A(L/r)^{Dθ}`
axis-aligned cubes of side `r`, with fixed `0 ≤ θ < 1` and `C_A`. If `D/2 < α < (D+1)/2` and
`θ < 2β`, the polylogarithmic entropy bound of Theorem 2 (`S_A(|Ω⟩) ≤ C[log(en)]^a` with constants
independent of `n`) holds without an exact-divisibility assumption on the box. In particular,
finite-face regular boundaries are covered with `θ = (D−1)/D`. -/
theorem corollary_18 :
    (∀ (D d : ℕ) (α J μ0 gbar Δ θ CA : ℝ), 1 ≤ D → (D : ℝ) / 2 < α → α < (D + 1) / 2 → 2 ≤ d →
      0 ≤ J → 1 ≤ μ0 → 0 < Δ → 0 ≤ θ → θ < 1 → θ < 2 * beta D α → 0 ≤ CA →
      ∃ C a : ℝ, ∃ n0 : ℕ, ∀ (bc : BC) (ℓ : ℕ), n0 ≤ nSites D ℓ →
      ∀ (h : TwoLocal (microDims D ℓ d)) (Ω : Vec (microDims D ℓ d)) (E : ℝ),
        MicroAssump bc α J μ0 gbar Δ h Ω E →
          ∀ A : Finset (Site D ℓ), CoverCond bc A CA θ →
            entEntropy Ω A ≤ C * logen (nSites D ℓ) ^ a) ∧
    (∀ D N : ℕ, 1 ≤ D → ∃ CA : ℝ, 0 ≤ CA ∧ ∀ (bc : BC) (L : ℕ) (A : Finset (Site D L)),
      FiniteFaceBoundary bc A N → CoverCond bc A CA (((D : ℝ) - 1) / D)) := by sorry

end CollectivityEntanglement

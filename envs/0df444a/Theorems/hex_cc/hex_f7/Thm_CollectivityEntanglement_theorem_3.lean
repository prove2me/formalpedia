-- Prove2me | Theorems.hex_cc.hex_f7.Thm_CollectivityEntanglement_theorem_3
-- name    : CollectivityEntanglement.theorem_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:38:58.129715+00:00
-- url     : https://prove2.me/theorems/ccf798b1-46b5-5d88-875b-1cff2edaddfe
-- title:
--   Theorem 3 — critical point α = (D+1)/2: S_A ≤ C_ε n^ε
-- statement:
--   Assume the microscopic hypotheses with D ≥ 2 and α = (D+1)/2. Let A|A^c be a regular codimension-one cut: identifying A with the union of its unit lattice cells, its boundary can be covered by at most C_A(ℓΛ/r)^{D−1} axis-aligned cubes of side r for every 1 ≤ r ≤ ℓΛ (periodic covering convention for periodic boundaries). Then for every ε > 0 there are C_ε and n0(ε) with S_A(|Ω⟩) ≤ C_ε n^ε for n ≥ n0(ε); the constants depend only on ε, C_A and the fixed microscopic parameters.
--
--   Differences from the source:
--   - reading: "identifying A with the union of its unit lattice cells, its boundary can be covered by at most C_A(ℓ_Λ/r)^{D−1} axis-aligned cubes of side r for every 1 ≤ r ≤ ℓ_Λ" (periodic covering convention for periodic boundaries) → cells x + [0,1]^D ⊆ ℝ^D (for periodic boundaries with all ℓℤ^D-translates); boundary = topological frontier in ℝ^D; covered by at most N closed cubes c + [0,r]^D with real corners (periodic: with their ℓℤ^D-translates); r ranges over the integers 1 ≤ r ≤ ℓ; reason: the paper does not fix the cell or the cube convention; centred cells change C_A only by a dimension factor; the hierarchy blocks have integer sides, which is the only use of r in the proof (Eq. (S.643))
--   - reading: ḡ := g₀ + Jγ₀ of the given H (Eq. (S.10)) and ∆ the gap of H, both fixed independently of n → ḡ any fixed upper bound on g₀ + Jγ₀ (‖h_i‖ + J n^{−β}Σ_{j≠i′}µ_{i′j}r_{i′j}^{−α} ≤ ḡ for all i, i′) and ∆ any fixed lower bound on the gap (H − E₀ ≥ ∆(1 − |Ω⟩⟨Ω|)); reason: Supplementary Note 1 A fixes ḡ and "the gap lower bound ∆" independently of n; the exact values are admissible choices, so the reading specializes to the printed statement
--   - encoding: coupling constant J (positive, fixed) → 0 ≤ J; reason: nondegeneracy condition: for J < 0 the Kac bound (S.7) cannot hold for n ≥ 2, so no instance is excluded
--   - encoding: for all sufficiently large n → ∃ n₀ quantified before the boundary condition, the side ℓ, the Hamiltonian and the cut, with the bound for every n = ℓ^D ≥ n₀; reason: the paper states that n₀ depends only on the fixed parameters (p. 3, PDF 18); same instances
-- source:
--   D. Kim, T. Kuwahara, Collectivity limits quantum entanglement, arXiv:2609.36113v2, Supplementary Theorem 3, p. 69 (PDF 84)

import Mathlib
import Definitions.hex_89.hex_f5.Def_CollectivityEntanglement_Induction

set_option autoImplicit false

open scoped BigOperators Matrix

namespace CollectivityEntanglement

open Classical

/-- Theorem 3 (Supplementary p. 69, PDF 84). Assume the microscopic hypotheses with `D ≥ 2` and
`α = (D+1)/2`. Let `A|A^c` be a regular codimension-one cut: identifying `A` with the union of its
unit lattice cells, its boundary can be covered by at most `C_A(ℓ_Λ/r)^{D−1}` axis-aligned cubes of
side `r` for every `1 ≤ r ≤ ℓ_Λ` (periodic covering convention for periodic boundaries). Then for
every `ε > 0` there are `C_ε` and `n₀(ε)` with `S_A(|Ω⟩) ≤ C_ε n^ε` for `n ≥ n₀(ε)`; the constants
depend only on `ε`, `C_A` and the fixed microscopic parameters. -/
theorem theorem_3 (D d : ℕ) (α J μ0 gbar Δ : ℝ) (hd : 2 ≤ d) (hJ : 0 ≤ J) (hμ0 : 1 ≤ μ0) (hΔ : 0 < Δ) (hD : 2 ≤ D) (hα : α = (D + 1) / 2) (CA : ℝ) (hCA : 0 ≤ CA) (ε : ℝ)
    (hε : 0 < ε) :
    ∃ C : ℝ, ∃ n0 : ℕ, ∀ (bc : BC) (ℓ : ℕ), n0 ≤ nSites D ℓ →
      ∀ (h : TwoLocal (microDims D ℓ d)) (Ω : Vec (microDims D ℓ d)) (E : ℝ),
        MicroAssump bc α J μ0 gbar Δ h Ω E →
          ∀ A : Finset (Site D ℓ), CoverCond bc A CA (((D : ℝ) - 1) / D) →
            entEntropy Ω A ≤ C * (nSites D ℓ : ℝ) ^ ε := by sorry

end CollectivityEntanglement

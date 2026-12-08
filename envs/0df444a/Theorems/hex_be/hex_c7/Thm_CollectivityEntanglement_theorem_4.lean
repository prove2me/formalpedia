-- Prove2me | Theorems.hex_be.hex_c7.Thm_CollectivityEntanglement_theorem_4
-- name    : CollectivityEntanglement.theorem_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:38:38.086308+00:00
-- url     : https://prove2.me/theorems/bec7b8b3-5324-5d59-b638-af9b67c3ec14
-- title:
--   Theorem 4 — supercritical range: S_A ≤ C_ε n^{(2α−D−1)/(D−1)+ε}
-- statement:
--   Assume the microscopic hypotheses with D ≥ 2 and (D+1)/2 < α < D, and the uniform codimension-one covering hypothesis of Theorem 3. Then for every ε > 0 there are C_ε, n0(ε) with S_A(|Ω⟩) ≤ C_ε n^{η_α+ε} = C_ε n^{(2α−D−1)/(D−1)+ε} for n ≥ n0(ε), constants depending only on ε, C_A and the fixed microscopic parameters. On an exact hierarchy it is enough to assume (S.557) with θ = (D−1)/D. For 0 < ε < 1 − η_α the bound is subvolume.
--
--   Differences from the source:
--   - reading: "identifying A with the union of its unit lattice cells, its boundary can be covered by at most C_A(ℓ_Λ/r)^{D−1} axis-aligned cubes of side r for every 1 ≤ r ≤ ℓ_Λ" (periodic covering convention for periodic boundaries) → cells x + [0,1]^D ⊆ ℝ^D (for periodic boundaries with all ℓℤ^D-translates); boundary = topological frontier in ℝ^D; covered by at most N closed cubes c + [0,r]^D with real corners (periodic: with their ℓℤ^D-translates); r ranges over the integers 1 ≤ r ≤ ℓ; reason: the paper does not fix the cell or the cube convention; centred cells change C_A only by a dimension factor; the hierarchy blocks have integer sides, which is the only use of r in the proof (Eq. (S.643))
--   - reading: ḡ := g₀ + Jγ₀ of the given H (Eq. (S.10)) and ∆ the gap of H, both fixed independently of n → ḡ any fixed upper bound on g₀ + Jγ₀ (‖h_i‖ + J n^{−β}Σ_{j≠i′}µ_{i′j}r_{i′j}^{−α} ≤ ḡ for all i, i′) and ∆ any fixed lower bound on the gap (H − E₀ ≥ ∆(1 − |Ω⟩⟨Ω|)); reason: Supplementary Note 1 A fixes ḡ and "the gap lower bound ∆" independently of n; the exact values are admissible choices, so the reading specializes to the printed statement
--   - encoding: coupling constant J (positive, fixed) → 0 ≤ J; reason: nondegeneracy condition: for J < 0 the Kac bound (S.7) cannot hold for n ≥ 2, so no instance is excluded
--   - encoding: for all sufficiently large n → ∃ n₀ quantified before the boundary condition, the side ℓ, the Hamiltonian and the cut, with the bound for every n = ℓ^D ≥ n₀; reason: the paper states that n₀ depends only on the fixed parameters (p. 3, PDF 18); same instances
--   - reading: "on an exact hierarchy it is enough to assume Eq. (S.557) with θ = (D−1)/D" → second conjunct: for boxes of side 2^m and the dyadic hierarchy (S.649) of the proof (ν, t of Eqs. (S.690)-(S.691), exact tilings, stopped at the first s with n^{(s)} ≤ n^t), the cut condition (S.557) with θ = (D−1)/D suffices; reason: the hierarchy of Supplementary Note 11 A is the one the sentence refers to
--   - encoding: "for 0 < ε < 1 − η_α the bound is subvolume" → third conjunct: ε < 1 − η_α → η_α + ε < 1; reason: same content
-- source:
--   D. Kim, T. Kuwahara, Collectivity limits quantum entanglement, arXiv:2609.36113v2, Supplementary Theorem 4, p. 73 (PDF 88)

import Mathlib
import Definitions.hex_89.hex_f5.Def_CollectivityEntanglement_Induction

set_option autoImplicit false

open scoped BigOperators Matrix

namespace CollectivityEntanglement

open Classical

/-- Theorem 4 (Supplementary p. 73, PDF 88). Assume the microscopic hypotheses with `D ≥ 2` and
`(D+1)/2 < α < D`, and the uniform codimension-one covering hypothesis of Theorem 3. Then for every
`ε > 0` there are `C_ε` and `n₀(ε)` with `S_A(|Ω⟩) ≤ C_ε n^{η_α+ε} = C_ε n^{(2α−D−1)/(D−1)+ε}` for
`n ≥ n₀(ε)`, the constants depending only on `ε`, `C_A` and the fixed microscopic parameters. On an
exact hierarchy it is enough to assume Eq. (S.557) with `θ = (D−1)/D` (here: the dyadic hierarchy
(S.649) of the proof, with `ν`, `t` of Eqs. (S.690)-(S.691), on a box of side a power of two). For
`0 < ε < 1 − η_α` the bound is subvolume. -/
theorem theorem_4 (D d : ℕ) (α J μ0 gbar Δ : ℝ) (hd : 2 ≤ d) (hJ : 0 ≤ J) (hμ0 : 1 ≤ μ0) (hΔ : 0 < Δ) (hD : 2 ≤ D) (hαlow : ((D : ℝ) + 1) / 2 < α) (hαD : α < D) (CA : ℝ)
    (hCA : 0 ≤ CA) (ε : ℝ) (hε : 0 < ε) :
    (∃ C : ℝ, ∃ n0 : ℕ, ∀ (bc : BC) (ℓ : ℕ), n0 ≤ nSites D ℓ →
      ∀ (h : TwoLocal (microDims D ℓ d)) (Ω : Vec (microDims D ℓ d)) (E : ℝ),
        MicroAssump bc α J μ0 gbar Δ h Ω E →
          ∀ A : Finset (Site D ℓ), CoverCond bc A CA (((D : ℝ) - 1) / D) →
            entEntropy Ω A ≤ C * (nSites D ℓ : ℝ) ^ (etaAlpha D α + ε)) ∧
    (∃ C : ℝ, ∃ n0 : ℕ, ∀ (bc : BC) (ℓΛ : ℕ), (∃ m : ℕ, ℓΛ = 2 ^ m) → n0 ≤ nSites D ℓΛ →
      ∀ (h : TwoLocal (microDims D ℓΛ d)) (Ω : Vec (microDims D ℓΛ d)) (E : ℝ),
        MicroAssump bc α J μ0 gbar Δ h Ω E →
      ∀ S : Skeleton D ℓΛ, S.IsDyadic (nuSuper D α ε) (tSuper D α ε) →
      ∀ A : Finset (Site D ℓΛ), S.CutCond A CA (((D : ℝ) - 1) / D) →
        entEntropy Ω A ≤ C * (nSites D ℓΛ : ℝ) ^ (etaAlpha D α + ε)) ∧
    (ε < 1 - etaAlpha D α → etaAlpha D α + ε < 1) := by sorry

end CollectivityEntanglement

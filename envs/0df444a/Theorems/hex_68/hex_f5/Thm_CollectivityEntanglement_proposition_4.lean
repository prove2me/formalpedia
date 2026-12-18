-- Prove2me | Theorems.hex_68.hex_f5.Thm_CollectivityEntanglement_proposition_4
-- name    : CollectivityEntanglement.proposition_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:22:02.784656+00:00
-- url     : https://prove2.me/theorems/68f52dfc-abfe-5278-bfdd-2d9bcfb79104
-- title:
--   Proposition 4 — internal block Hamiltonian on the low-flip sector
-- statement:
--   For any nonempty L ⊆ Λ and integer z ≥ 0: ‖Π_{L,≤z} H́_L Π_{L,≤z}‖ ≤ 8Jzγ̄_L√|L|/n^β + 2ḡz + 2δ*√(z|L|).
--
--   Differences from the source:
--   - reading: ḡ := g₀ + Jγ₀ of the given H (Eq. (S.10)) and ∆ the gap of H, both fixed independently of n → ḡ any fixed upper bound on g₀ + Jγ₀ (‖h_i‖ + J n^{−β}Σ_{j≠i′}µ_{i′j}r_{i′j}^{−α} ≤ ḡ for all i, i′) and ∆ any fixed lower bound on the gap (H − E₀ ≥ ∆(1 − |Ω⟩⟨Ω|)); reason: Supplementary Note 1 A fixes ḡ and "the gap lower bound ∆" independently of n; the exact values are admissible choices, so the reading specializes to the printed statement
--   - encoding: q_i := ⟨Ω|Q_i|Ω⟩ = 1 − λ_{0,i}², q_* := max_i q_i, λ_* := (1 − q_*)^{1/2} → q_i := 1 − λ_max(ρ_i), q_* := ⨆_i q_i, λ_* := (1 − q_*)^{1/2}; reason: for the top-eigenvector reference vectors of (S.17) both expressions coincide; the maximum over the finite nonempty site set is the supremum
--   - encoding: (ℂ^d)^{⊗Λ}, operators and their operator norms → functions on configurations, complex matrices indexed by configurations, L2 operator norm; P_i, Q_i from unit reference vectors; Π_{X,z}, Π_{X,≤z} as sums of the sector projections ⊗_{S}Q ⊗_{X∖S}P; reason: Lean convention; for unit reference vectors these are the spectral projections of M_X (S.21), same instances
--   - encoding: coupling constant J (positive, fixed) → 0 ≤ J; reason: nondegeneracy condition: for J < 0 the Kac bound (S.7) cannot hold for n ≥ 2, so no instance is excluded
--   - encoding: δ_* (S.89) → deltaStar J γ₀ ḡ q_* = (1 − q_*)^{−1/2}[16Jγ₀ + ḡ(1 + (1 − q_*)^{−1/2})]√q_*; reason: λ_* = (1 − q_*)^{1/2}; same value
-- source:
--   D. Kim, T. Kuwahara, Collectivity limits quantum entanglement, arXiv:2609.36113v2, Supplementary Proposition 4, p. 11 (PDF 26)

import Mathlib
import Definitions.hex_c5.hex_93.Def_CollectivityEntanglement_Deviation

set_option autoImplicit false

open scoped BigOperators Matrix

namespace CollectivityEntanglement

open Classical

/-- Proposition 4 (Supplementary p. 11, PDF 26). Under the microscopic assumptions, with the
reference vectors of Eq. (S.17), for any nonempty `L ⊆ Λ` and integer `z ≥ 0`:
`‖Π_{L,≤z} H́_L Π_{L,≤z}‖ ≤ 8Jzγ̄_L√|L|/n^β + 2ḡz + 2δ_*√(z|L|)`, with `δ_*` of Eq. (S.89). -/
theorem proposition_4 (D d : ℕ) (α J μ0 gbar Δ : ℝ) (hD : 1 ≤ D) (hα0 : 0 ≤ α) (hαD : α < D) (hd : 2 ≤ d)
    (hJ : 0 ≤ J) (hμ0 : 1 ≤ μ0) (hΔ : 0 < Δ) (bc : BC) (ℓ : ℕ) (hℓ : 2 ≤ ℓ)
    (h : TwoLocal (microDims D ℓ d)) (Ω : Vec (microDims D ℓ d)) (E : ℝ)
    (hmic : MicroAssump bc α J μ0 gbar Δ h Ω E) (e : RefVecs (microDims D ℓ d)) (he : IsRefOf Ω e) (L : Finset (Site D ℓ)) (hL : L.Nonempty) (z : ℕ) :
    opNorm (piLe e L z * (h.center e).internal L * piLe e L z) ≤
      8 * J * z * gammaBar bc α μ0 L * Real.sqrt L.card / (nSites D ℓ : ℝ) ^ beta D α +
        2 * gbar * z +
        2 * deltaStar J (gamma0 bc D ℓ α μ0) gbar (qStar Ω) * Real.sqrt ((z : ℝ) * L.card) := by sorry

end CollectivityEntanglement

-- Prove2me | Theorems.hex_99.hex_8f.Thm_CollectivityEntanglement_lemma_2
-- name    : CollectivityEntanglement.lemma_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:19:23.143848+00:00
-- url     : https://prove2.me/theorems/998f53b3-f413-5c51-a797-1d9952fa03a2
-- title:
--   Lemma 2 — conditional complement interaction ‖⟨ϕ₀|H́_{i,i^c}|ϕ₀⟩‖ ≤ 16Jγ₀√q_*/λ_*
-- statement:
--   For the complement Schmidt vector |ϕ0⟩_{i^c} of |Ω⟩ at site i: ‖⟨ϕ0|_{i^c} H́_{i,i^c} |ϕ0⟩_{i^c}‖ ≤ 16Jγ0√q*/λ*.
--
--   Differences from the source:
--   - reading: ḡ := g₀ + Jγ₀ of the given H (Eq. (S.10)) and ∆ the gap of H, both fixed independently of n → ḡ any fixed upper bound on g₀ + Jγ₀ (‖h_i‖ + J n^{−β}Σ_{j≠i′}µ_{i′j}r_{i′j}^{−α} ≤ ḡ for all i, i′) and ∆ any fixed lower bound on the gap (H − E₀ ≥ ∆(1 − |Ω⟩⟨Ω|)); reason: Supplementary Note 1 A fixes ḡ and "the gap lower bound ∆" independently of n; the exact values are admissible choices, so the reading specializes to the printed statement
--   - encoding: q_i := ⟨Ω|Q_i|Ω⟩ = 1 − λ_{0,i}², q_* := max_i q_i, λ_* := (1 − q_*)^{1/2} → q_i := 1 − λ_max(ρ_i), q_* := ⨆_i q_i, λ_* := (1 − q_*)^{1/2}; reason: for the top-eigenvector reference vectors of (S.17) both expressions coincide; the maximum over the finite nonempty site set is the supremum
--   - encoding: (ℂ^d)^{⊗Λ}, operators and their operator norms → functions on configurations, complex matrices indexed by configurations, L2 operator norm; P_i, Q_i from unit reference vectors; Π_{X,z}, Π_{X,≤z} as sums of the sector projections ⊗_{S}Q ⊗_{X∖S}P; reason: Lean convention; for unit reference vectors these are the spectral projections of M_X (S.21), same instances
--   - encoding: coupling constant J (positive, fixed) → 0 ≤ J; reason: nondegeneracy condition: for J < 0 the Kac bound (S.7) cannot hold for n ≥ 2, so no instance is excluded
--   - encoding: ⟨ϕ₀|_{i^c}·|ϕ₀⟩_{i^c} with the complement Schmidt vector of (S.17) → condOp with φ = (⟨0|_i ⊗ 1)Ω/λ_{0,i}, λ_{0,i} = λ_max(ρ_i)^{1/2}; reason: P_iΩ = λ_{0,i}|0⟩_i|ϕ₀⟩_{i^c} for the top Schmidt vector; same object
-- source:
--   D. Kim, T. Kuwahara, Collectivity limits quantum entanglement, arXiv:2609.36113v2, Supplementary Lemma 2, p. 10 (PDF 25)

import Mathlib
import Definitions.hex_c5.hex_93.Def_CollectivityEntanglement_Deviation

set_option autoImplicit false

open scoped BigOperators Matrix

namespace CollectivityEntanglement

open Classical

/-- Lemma 2 (Supplementary p. 10, PDF 25). Under the microscopic assumptions, with the reference
vectors of Eq. (S.17), the complement Schmidt vector `|ϕ₀⟩_{i^c}` of `|Ω⟩` at site `i` satisfies
`‖⟨ϕ₀|_{i^c} H́_{i,i^c} |ϕ₀⟩_{i^c}‖ ≤ 16Jγ₀√q_*/λ_*`. -/
theorem lemma_2 (D d : ℕ) (α J μ0 gbar Δ : ℝ) (hD : 1 ≤ D) (hα0 : 0 ≤ α) (hαD : α < D) (hd : 2 ≤ d)
    (hJ : 0 ≤ J) (hμ0 : 1 ≤ μ0) (hΔ : 0 < Δ) (bc : BC) (ℓ : ℕ) (hℓ : 2 ≤ ℓ)
    (h : TwoLocal (microDims D ℓ d)) (Ω : Vec (microDims D ℓ d)) (E : ℝ)
    (hmic : MicroAssump bc α J μ0 gbar Δ h Ω E) (e : RefVecs (microDims D ℓ d)) (he : IsRefOf Ω e) (i : Site D ℓ) :
    opNorm (condOp i (phi0 Ω e i) ((h.center e).inter {i} (Finset.univ.erase i))) ≤
      16 * J * gamma0 bc D ℓ α μ0 * Real.sqrt (qStar Ω) / lamStar Ω := by sorry

end CollectivityEntanglement

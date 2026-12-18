-- Prove2me | Theorems.hex_c5.hex_cf.Thm_CollectivityEntanglement_lemma_5
-- name    : CollectivityEntanglement.lemma_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:24:16.74148+00:00
-- url     : https://prove2.me/theorems/c5cf7d16-d49c-5872-a0d1-5ff1335ce15b
-- title:
--   Lemma 5 — ground-state deviation tail ‖Π_{C,>a_C+2r}|Ω⟩‖ ≤ 2exp(−2r√(∆/G))
-- statement:
--   Set G := 2ḡn. For C ⊆ Λ let µ_C := ⟨Ω|M_C|Ω⟩, a_C := min{|C|, ⌊2µ_C⌋}. For every integer r ≥ 0: ‖Π_{C,>a_C+2r}|Ω⟩‖ ≤ 2exp(−2r√(∆/G)).
--
--   Differences from the source:
--   - reading: ḡ := g₀ + Jγ₀ of the given H (Eq. (S.10)) and ∆ the gap of H, both fixed independently of n → ḡ any fixed upper bound on g₀ + Jγ₀ (‖h_i‖ + J n^{−β}Σ_{j≠i′}µ_{i′j}r_{i′j}^{−α} ≤ ḡ for all i, i′) and ∆ any fixed lower bound on the gap (H − E₀ ≥ ∆(1 − |Ω⟩⟨Ω|)); reason: Supplementary Note 1 A fixes ḡ and "the gap lower bound ∆" independently of n; the exact values are admissible choices, so the reading specializes to the printed statement
--   - encoding: (ℂ^d)^{⊗Λ}, operators and their operator norms → functions on configurations, complex matrices indexed by configurations, L2 operator norm; P_i, Q_i from unit reference vectors; Π_{X,z}, Π_{X,≤z} as sums of the sector projections ⊗_{S}Q ⊗_{X∖S}P; reason: Lean convention; for unit reference vectors these are the spectral projections of M_X (S.21), same instances
--   - encoding: coupling constant J (positive, fixed) → 0 ≤ J; reason: nondegeneracy condition: for J < 0 the Kac bound (S.7) cannot hold for n ≥ 2, so no instance is excluded
-- source:
--   D. Kim, T. Kuwahara, Collectivity limits quantum entanglement, arXiv:2609.36113v2, Supplementary Lemma 5, p. 16 (PDF 31)

import Mathlib
import Definitions.hex_c5.hex_93.Def_CollectivityEntanglement_Deviation

set_option autoImplicit false

open scoped BigOperators Matrix

namespace CollectivityEntanglement

open Classical

/-- Lemma 5 (Supplementary p. 16, PDF 31). Under the microscopic assumptions, with the reference
vectors of Eq. (S.17), set `G := 2ḡn`. For `C ⊆ Λ` let `µ_C := ⟨Ω|M_C|Ω⟩` and
`a_C := min{|C|, ⌊2µ_C⌋}`. For every integer `r ≥ 0`: `‖Π_{C,>a_C+2r}|Ω⟩‖ ≤ 2 exp(−2r√(∆/G))`. -/
theorem lemma_5 (D d : ℕ) (α J μ0 gbar Δ : ℝ) (hD : 1 ≤ D) (hα0 : 0 ≤ α) (hαD : α < D) (hd : 2 ≤ d)
    (hJ : 0 ≤ J) (hμ0 : 1 ≤ μ0) (hΔ : 0 < Δ) (bc : BC) (ℓ : ℕ) (hℓ : 2 ≤ ℓ)
    (h : TwoLocal (microDims D ℓ d)) (Ω : Vec (microDims D ℓ d)) (E : ℝ)
    (hmic : MicroAssump bc α J μ0 gbar Δ h Ω E) (e : RefVecs (microDims D ℓ d)) (he : IsRefOf Ω e) (C : Finset (Site D ℓ)) (r : ℕ) :
    let G : ℝ := 2 * gbar * nSites D ℓ
    let μC : ℝ := (expect (devNum e C) Ω).re
    let aC : ℕ := min C.card ⌊2 * μC⌋₊
    vnorm (piGt e C (aC + 2 * r) *ᵥ Ω) ≤ 2 * Real.exp (-(2 * r * Real.sqrt (Δ / G))) := by sorry

end CollectivityEntanglement

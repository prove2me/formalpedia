-- Prove2me | Theorems.hex_c6.hex_9d.Thm_CollectivityEntanglement_proposition_5
-- name    : CollectivityEntanglement.proposition_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:22:22.391045+00:00
-- url     : https://prove2.me/theorems/c69db7f2-d6f6-515c-97ff-511653347532
-- title:
--   Proposition 5 — the shell-hopping bound with a complement cutoff
-- statement:
--   Let L be a hypercubic block and z' > z ≥ 0 integers. Then ‖Π_{L^c,≤m0}Π_{L,z'}HΠ_{L,z}Π_{L^c,≤m0}‖ ≤ 8Jz'γ̄_L√|L|/n^β + δ*(√z + √z')√|L| + (16J/n^β)[C_{occ,1}C_{occ,2}F_α(n,m0)√(z'|L|log(en)) + (3^D − 1)(µ0 − 1)√(z'|∂L|)]. For a general subset L the same holds with ∂L replaced by the Moore boundary ∂_M L := {i ∈ L : S_i ∩ L^c ≠ ∅}.
--
--   Differences from the source:
--   - reading: ḡ := g₀ + Jγ₀ of the given H (Eq. (S.10)) and ∆ the gap of H, both fixed independently of n → ḡ any fixed upper bound on g₀ + Jγ₀ (‖h_i‖ + J n^{−β}Σ_{j≠i′}µ_{i′j}r_{i′j}^{−α} ≤ ḡ for all i, i′) and ∆ any fixed lower bound on the gap (H − E₀ ≥ ∆(1 − |Ω⟩⟨Ω|)); reason: Supplementary Note 1 A fixes ḡ and "the gap lower bound ∆" independently of n; the exact values are admissible choices, so the reading specializes to the printed statement
--   - encoding: q_i := ⟨Ω|Q_i|Ω⟩ = 1 − λ_{0,i}², q_* := max_i q_i, λ_* := (1 − q_*)^{1/2} → q_i := 1 − λ_max(ρ_i), q_* := ⨆_i q_i, λ_* := (1 − q_*)^{1/2}; reason: for the top-eigenvector reference vectors of (S.17) both expressions coincide; the maximum over the finite nonempty site set is the supremum
--   - encoding: (ℂ^d)^{⊗Λ}, operators and their operator norms → functions on configurations, complex matrices indexed by configurations, L2 operator norm; P_i, Q_i from unit reference vectors; Π_{X,z}, Π_{X,≤z} as sums of the sector projections ⊗_{S}Q ⊗_{X∖S}P; reason: Lean convention; for unit reference vectors these are the spectral projections of M_X (S.21), same instances
--   - encoding: coupling constant J (positive, fixed) → 0 ≤ J; reason: nondegeneracy condition: for J < 0 the Kac bound (S.7) cannot hold for n ≥ 2, so no instance is excluded
--   - reading: "a hypercubic block" L, nonempty proper → IsCube (for periodic boundaries the cube may wrap around), L and L^c nonempty, complement cutoff m₀ ≤ |L^c|; reason: the paper fixes "a nonempty proper block L" and "0 ≤ m₀ ≤ |L^c|" (p. 12); the counting (S.127) holds for wrapped cubes
--   - encoding: δ_* (S.89) → deltaStar J γ₀ ḡ q_*; reason: same value
-- source:
--   D. Kim, T. Kuwahara, Collectivity limits quantum entanglement, arXiv:2609.36113v2, Supplementary Proposition 5, p. 14 (PDF 29)

import Mathlib
import Definitions.hex_c5.hex_93.Def_CollectivityEntanglement_Deviation

set_option autoImplicit false

open scoped BigOperators Matrix

namespace CollectivityEntanglement

open Classical

/-- Proposition 5 (Supplementary p. 14, PDF 29). Under the microscopic assumptions, with the
reference vectors of Eq. (S.17), let `L` be a hypercubic block (nonempty, proper), `m₀ ≤ |L^c|` a
complement cutoff and `z' > z ≥ 0` integers. Then
`‖Π_{L^c,≤m₀}Π_{L,z'} H Π_{L,z}Π_{L^c,≤m₀}‖ ≤ 8Jz'γ̄_L√|L|/n^β + δ_*(√z + √z')√|L|
+ (16J/n^β)[C_{occ,1}C_{occ,2}F_α(n,m₀)√(z'|L| log(en)) + (3^D − 1)(µ₀ − 1)√(z'|∂L|)]`. For a
general subset `L` the same holds with `∂L` replaced by the Moore boundary `∂_M L`. -/
theorem proposition_5 (D d : ℕ) (α J μ0 gbar Δ : ℝ) (hD : 1 ≤ D) (hα0 : 0 ≤ α) (hαD : α < D) (hd : 2 ≤ d)
    (hJ : 0 ≤ J) (hμ0 : 1 ≤ μ0) (hΔ : 0 < Δ) (bc : BC) (ℓ : ℕ) (hℓ : 2 ≤ ℓ)
    (h : TwoLocal (microDims D ℓ d)) (Ω : Vec (microDims D ℓ d)) (E : ℝ)
    (hmic : MicroAssump bc α J μ0 gbar Δ h Ω E) (e : RefVecs (microDims D ℓ d)) (he : IsRefOf Ω e) :
    let bound : Finset (Site D ℓ) → ℕ → ℕ → ℕ → Finset (Site D ℓ) → ℝ := fun L z z' m0 dL =>
      8 * J * z' * gammaBar bc α μ0 L * Real.sqrt L.card / (nSites D ℓ : ℝ) ^ beta D α +
      deltaStar J (gamma0 bc D ℓ α μ0) gbar (qStar Ω) * (Real.sqrt z + Real.sqrt z') *
        Real.sqrt L.card +
      16 * J / (nSites D ℓ : ℝ) ^ beta D α *
        (Cocc1 D α * Cocc2 D * Fnm D α (nSites D ℓ) m0 *
            Real.sqrt ((z' : ℝ) * L.card * Real.log (Real.exp 1 * nSites D ℓ)) +
          ((3 : ℝ) ^ D - 1) * (μ0 - 1) * Real.sqrt ((z' : ℝ) * dL.card))
    (∀ (L : Finset (Site D ℓ)) (side : ℕ), IsCube bc L side → L.Nonempty → Lᶜ.Nonempty →
      ∀ (z z' m0 : ℕ), z < z' → m0 ≤ Lᶜ.card →
        opNorm (piLe e Lᶜ m0 * piEq e L z' * h.ham * piEq e L z * piLe e Lᶜ m0) ≤
          bound L z z' m0 (innerBoundary bc L)) ∧
    (∀ L : Finset (Site D ℓ), L.Nonempty → Lᶜ.Nonempty →
      ∀ (z z' m0 : ℕ), z < z' → m0 ≤ Lᶜ.card →
        opNorm (piLe e Lᶜ m0 * piEq e L z' * h.ham * piEq e L z * piLe e Lᶜ m0) ≤
          bound L z z' m0 (mooreBoundary bc L)) := by sorry

end CollectivityEntanglement

-- Prove2me | Theorems.hex_56.hex_33.Thm_QCloneFan_eq_127
-- name    : QCloneFan.eq_127
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:03:13.97032+00:00
-- url     : https://prove2.me/theorems/5633c05e-69b7-5348-ad45-bfee922ee6d2
-- title:
--   Eq. (127) — Duan–Guo bound η ≤ 1/(1 + |⟨Ψ₀|Ψ₁⟩|), attained
-- statement:
--   Let `Ψ₀, Ψ₁` be unit vectors of a finite-dimensional `H` with `|⟨Ψ₀|Ψ₁⟩| < 1`. (i) Every probabilistic cloner (126) with equal success probability `η` — a unitary `U` on input ⊗ blank ⊗ probe, unit blank `Σ`, unit probe states `m_p, m₀, m₁` and failure vectors `Φ₀, Φ₁` whose probe part is orthogonal to `m₀` and `m₁`, with `U(Ψ_i Σ m_p) = √η Ψ_iΨ_i m_i + √(1−η) Φ_i` — has `η ≤ 1/(1 + |⟨Ψ₀|Ψ₁⟩|)`; (ii) some such cloner (with a large enough probe) attains `η = 1/(1 + |⟨Ψ₀|Ψ₁⟩|)`.
--
--   Differences from the source:
--   - reading: two linearly independent states S = {|Ψ₀⟩, |Ψ₁⟩} (p. 34) → unit Ψ₀, Ψ₁ with |⟨Ψ₀|Ψ₁⟩| < 1; reason: for two unit vectors linear independence is equivalent to |⟨Ψ₀|Ψ₁⟩| < 1; the hypothesis is the source's own (p. 34)
--   - reading: "the optimal probabilistic quantum cloning is to let η = 1/(1+|⟨Ψ₀|Ψ₁⟩|)" → a cloner attaining η = 1/(1+|⟨Ψ₀|Ψ₁⟩|) exists (probe ℂ^k, k large enough); reason: the attainment the sentence asserts
--   - encoding: "the reduced state of P is orthogonal to |m₀⟩ and |m₁⟩" → (I ⊗ ⟨m_i|)Φ_j = 0 for i, j ∈ {0, 1}; reason: the failure branches have no component on m₀, m₁
-- source:
--   H. Fan, Y.-N. Wang, L. Jing, J.-D. Yue, H.-D. Shi, Y.-L. Zhang, L.-Z. Mu, Quantum Cloning Machines and the Applications, arXiv:1301.2956v4, Sec. IV.A, Eq. (127), p. 34

import Mathlib
import Definitions.hex_2e.hex_0e.Def_QCloneFan_Basic

noncomputable section

namespace QCloneFan

open Matrix MeasureTheory
open scoped ComplexConjugate Kronecker ComplexOrder

/-- **Sec. IV.A, Eqs. (126)-(127)** (arXiv:1301.2956v4, p. 34; Duan and Guo). Let `Ψ₀, Ψ₁` be unit
vectors of a finite-dimensional `H` with `|⟨Ψ₀|Ψ₁⟩| < 1`. (i) Every probabilistic cloner (126) with
equal success probability `η` — a unitary `U` on input ⊗ blank ⊗ probe, unit blank `Σ`, unit probe
states `m_p, m₀, m₁` and failure vectors `Φ₀, Φ₁` whose probe part is orthogonal to `m₀` and `m₁`,
with `U(Ψ_i Σ m_p) = √η Ψ_iΨ_i m_i + √(1−η) Φ_i` — has `η ≤ 1/(1 + |⟨Ψ₀|Ψ₁⟩|)`; (ii) some such
cloner (with a large enough probe) attains `η = 1/(1 + |⟨Ψ₀|Ψ₁⟩|)`. -/
theorem eq_127 {H : Type} [Fintype H] [DecidableEq H] (Ψ₀ Ψ₁ : H → ℂ)
    (h₀ : IsUnitVec Ψ₀) (h₁ : IsUnitVec Ψ₁) (hne : ‖braket Ψ₀ Ψ₁‖ < 1) :
    let IsCloner : ∀ (K : Type) [Fintype K] [DecidableEq K], Matrix ((H × H) × K) ((H × H) × K) ℂ →
        ℝ → Prop := fun K _ _ U η =>
      U ∈ Matrix.unitaryGroup ((H × H) × K) ℂ ∧ 0 ≤ η ∧ η ≤ 1 ∧
      ∃ (blank : H → ℂ) (mp m₀ m₁ : K → ℂ) (Φ₀ Φ₁ : (H × H) × K → ℂ),
        IsUnitVec blank ∧ IsUnitVec mp ∧ IsUnitVec m₀ ∧ IsUnitVec m₁ ∧
        (∀ x : H × H, ∑ z, conj (m₀ z) * Φ₀ (x, z) = 0 ∧ ∑ z, conj (m₁ z) * Φ₀ (x, z) = 0 ∧
          ∑ z, conj (m₀ z) * Φ₁ (x, z) = 0 ∧ ∑ z, conj (m₁ z) * Φ₁ (x, z) = 0) ∧
        U *ᵥ (fun p => Ψ₀ p.1.1 * blank p.1.2 * mp p.2) =
          (fun p => (Real.sqrt η : ℂ) * (Ψ₀ p.1.1 * Ψ₀ p.1.2 * m₀ p.2) +
            (Real.sqrt (1 - η) : ℂ) * Φ₀ p) ∧
        U *ᵥ (fun p => Ψ₁ p.1.1 * blank p.1.2 * mp p.2) =
          (fun p => (Real.sqrt η : ℂ) * (Ψ₁ p.1.1 * Ψ₁ p.1.2 * m₁ p.2) +
            (Real.sqrt (1 - η) : ℂ) * Φ₁ p)
    (∀ (K : Type) [Fintype K] [DecidableEq K] (U : Matrix ((H × H) × K) ((H × H) × K) ℂ) (η : ℝ),
      IsCloner K U η → η ≤ 1 / (1 + ‖braket Ψ₀ Ψ₁‖)) ∧
    ∃ (k : ℕ) (U : Matrix ((H × H) × Fin k) ((H × H) × Fin k) ℂ),
      IsCloner (Fin k) U (1 / (1 + ‖braket Ψ₀ Ψ₁‖)) := by sorry

end QCloneFan

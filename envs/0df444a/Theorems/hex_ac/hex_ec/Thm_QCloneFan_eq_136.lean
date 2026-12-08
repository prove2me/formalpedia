-- Prove2me | Theorems.hex_ac.hex_ec.Thm_QCloneFan_eq_136
-- name    : QCloneFan.eq_136
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:03:28.776942+00:00
-- url     : https://prove2.me/theorems/aceca1ed-7ab7-525c-9d07-31bcb7946686
-- title:
--   Eqs. (133)-(136) — probabilistic anti-cloning exists for linearly independent states; f ≤ 1/(1 + |⟨Ψ₁|Ψ₂⟩|)
-- statement:
--   Probabilistic anti-cloning `U(|Ψ_i⟩|Σ⟩|P₀⟩) = √f |Ψ_i⟩|Ψ_i^⊥⟩|P₀⟩ + Σ_j c_{ij}|Φ^j⟩|P_j⟩` (133) of qubit states, `|ψ⊥⟩` as in (32). (i) For linearly independent unit qubits `Ψ_1, …, Ψ_n` there is `f₀ > 0` such that for every `0 < f ≤ f₀` some unitary, unit blank, unit `Φ^j` and coefficients realize (133) (probes the standard basis `P_0, …, P_n`). (ii) For two linearly independent unit qubits and any realization of (133) with success amplitude `√f`, `f ≤ (1 − s)/(1 − s s⊥) = 1/(1 + s)` (136), where `s = |⟨Ψ₁|Ψ₂⟩|` and `s⊥ = |⟨Ψ₁⊥|Ψ₂⊥⟩| = s`.
--
--   Differences from the source:
--   - reading: "for a sufficiently small f … such a cloning machine always exists" → ∃ f₀ > 0 such that every 0 < f ≤ f₀ is realized; reason: the sentence of p. 36
--   - generalization: (136) for the special machine (135) → f ≤ (1−s)/(1−s s⊥) for every realization of (133) with two states; reason: the same inner-product argument bounds every realization; (135) is an instance
--   - reading: n = 2 input states (of the linearly independent family) → LinearIndependent ![Ψ₁, Ψ₂]; reason: the section assumes linearly independent inputs; it excludes only Ψ₁ ∥ Ψ₂, where (136) is undefined (0/0)
--   - encoding: Ψ⊥ of (32) → perpQubit ψ = (ψ₁*, −ψ₀*); reason: qubit inputs
-- source:
--   H. Fan, Y.-N. Wang, L. Jing, J.-D. Yue, H.-D. Shi, Y.-L. Zhang, L.-Z. Mu, Quantum Cloning Machines and the Applications, arXiv:1301.2956v4, Sec. IV.C, Eqs. (133)-(136), p. 36

import Mathlib
import Definitions.hex_2e.hex_0e.Def_QCloneFan_Basic

noncomputable section

namespace QCloneFan

open Matrix MeasureTheory
open scoped ComplexConjugate Kronecker ComplexOrder

/-- **Sec. IV.C, Eqs. (133)-(136)** (arXiv:1301.2956v4, pp. 35-36; Hardy and Song). Probabilistic
anti-cloning `U(|Ψ_i⟩|Σ⟩|P₀⟩) = √f |Ψ_i⟩|Ψ_i^⊥⟩|P₀⟩ + Σ_j c_{ij}|Φ^j⟩|P_j⟩` (133) of qubit states,
`|ψ⊥⟩` as in (32). (i) For linearly independent unit qubits `Ψ_1, …, Ψ_n` there is `f₀ > 0` such
that for every `0 < f ≤ f₀` some unitary, unit blank, unit `Φ^j` and coefficients realize (133)
(probes the standard basis `P_0, …, P_n`). (ii) For two linearly independent unit qubits and any
realization of (133) with success amplitude `√f`, `f ≤ (1 − s)/(1 − s s⊥) = 1/(1 + s)` (136), where
`s = |⟨Ψ₁|Ψ₂⟩|` and `s⊥ = |⟨Ψ₁⊥|Ψ₂⊥⟩| = s`. -/
theorem eq_136 :
    (∀ (n : ℕ) (Ψ : Fin n → Fin 2 → ℂ), (∀ i, IsUnitVec (Ψ i)) → LinearIndependent ℂ Ψ →
      ∃ f₀ : ℝ, 0 < f₀ ∧ ∀ f : ℝ, 0 < f → f ≤ f₀ →
        ∃ (U : Matrix ((Fin 2 × Fin 2) × Fin (n + 1)) ((Fin 2 × Fin 2) × Fin (n + 1)) ℂ)
          (blank : Fin 2 → ℂ) (Φ : Fin n → Fin 2 × Fin 2 → ℂ) (c : Matrix (Fin n) (Fin n) ℂ),
          U ∈ Matrix.unitaryGroup _ ℂ ∧ IsUnitVec blank ∧ (∀ j, IsUnitVec (Φ j)) ∧
          ∀ i, U *ᵥ (fun p => Ψ i p.1.1 * blank p.1.2 * ket 0 p.2) =
            fun p => (Real.sqrt f : ℂ) * (Ψ i p.1.1 * perpQubit (Ψ i) p.1.2 * ket 0 p.2) +
              ∑ j, c i j * (Φ j p.1 * ket j.succ p.2)) ∧
    (∀ (Ψ₁ Ψ₂ : Fin 2 → ℂ), IsUnitVec Ψ₁ → IsUnitVec Ψ₂ → LinearIndependent ℂ ![Ψ₁, Ψ₂] →
      let s := ‖braket Ψ₁ Ψ₂‖
      let sp := ‖braket (perpQubit Ψ₁) (perpQubit Ψ₂)‖
      sp = s ∧ (1 - s) / (1 - s * sp) = 1 / (1 + s) ∧
      ∀ (K : Type) [Fintype K] [DecidableEq K]
        (U : Matrix ((Fin 2 × Fin 2) × K) ((Fin 2 × Fin 2) × K) ℂ) (blank : Fin 2 → ℂ)
        (P : Fin 3 → K → ℂ) (Φ : Fin 2 → Fin 2 × Fin 2 → ℂ) (c : Matrix (Fin 2) (Fin 2) ℂ) (f : ℝ),
        U ∈ Matrix.unitaryGroup _ ℂ → IsUnitVec blank →
        (∀ j l, braket (P j) (P l) = if j = l then 1 else 0) → (∀ j, IsUnitVec (Φ j)) → 0 ≤ f →
        (∀ i : Fin 2, U *ᵥ (fun p => ![Ψ₁, Ψ₂] i p.1.1 * blank p.1.2 * P 0 p.2) =
          fun p => (Real.sqrt f : ℂ) *
              (![Ψ₁, Ψ₂] i p.1.1 * perpQubit (![Ψ₁, Ψ₂] i) p.1.2 * P 0 p.2) +
            ∑ j, c i j * (Φ j p.1 * P j.succ p.2)) →
        f ≤ (1 - s) / (1 - s * sp)) := by sorry

end QCloneFan

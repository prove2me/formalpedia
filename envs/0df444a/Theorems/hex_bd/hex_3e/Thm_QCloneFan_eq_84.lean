-- Prove2me | Theorems.hex_bd.hex_3e.Thm_QCloneFan_eq_84
-- name    : QCloneFan.eq_84
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:03:21.025487+00:00
-- url     : https://prove2.me/theorems/bd3eb1d4-7848-5736-9dd4-1045c1cd27cc
-- title:
--   Eqs. (76)-(84) — Cerf's qubit Pauli-channel cloner: identities (77)-(79), reductions (80)-(81), special case (84)
-- statement:
--   Qubits `A, B, C`, `U_{m,n} = X^m Z^n` (`m, n ∈ {0,1}`), `|Ψ⁺⟩ = (|00⟩ + |11⟩)/√2`. For every unit `ψ` and amplitudes `a_{α,β}` with `Σ|a|² = 1`, and `b_{m,n} = (1/2)Σ_{α,β}(−1)^{αn−βm} a_{α,β}` (79): (77) `|ψ⟩_A|Ψ⁺⟩_{BC} = (1/2)Σ_{m,n}(I ⊗ U_{m,−n} ⊗ U_{m,n})|Ψ⁺⟩_{AB}|ψ⟩_C`; (78) `Σ_{α,β} a_{α,β}(U_{α,β} ⊗ U_{α,−β} ⊗ I)|ψ⟩_A|Ψ⁺⟩_{BC} = Σ_{m,n} b_{m,n}(I ⊗ U_{m,−n} ⊗ U_{m,n})|Ψ⁺⟩_{AB}|ψ⟩_C` with `Σ|b|² = 1`; (80)-(81) `ρ_A = Σ|a_{α,β}|² U_{α,β}|ψ⟩⟨ψ|U†_{α,β}`, `ρ_C = Σ|b_{m,n}|² U_{m,n}|ψ⟩⟨ψ|U†_{m,n}`; and (82)-(84): if every `a_{α,β} = 1/2`, then `b_{0,0} = 1`, `b_{0,1} = b_{1,0} = b_{1,1} = 0`, `ρ_A = I/2` and `ρ_C = |ψ⟩⟨ψ|`.
--
--   Differences from the source:
--   - encoding: U_{m,n} = X^m Z^n, (−1)^{αn−βm} → gpauli 2 m n = Σ_k ω^{kn}|k+m⟩⟨k| (ω = −1) and (−1)^{αn+βm}; reason: same operators and signs for qubits
--   - encoding: qubits A, B, C → vectors on (Fin 2 × Fin 2) × Fin 2; reason: fixed register order ((A, B), C)
-- source:
--   H. Fan, Y.-N. Wang, L. Jing, J.-D. Yue, H.-D. Shi, Y.-L. Zhang, L.-Z. Mu, Quantum Cloning Machines and the Applications, arXiv:1301.2956v4, Sec. III.C, Eqs. (76)-(84), p. 22

import Mathlib
import Definitions.hex_2e.hex_0e.Def_QCloneFan_Basic

noncomputable section

namespace QCloneFan

open Matrix MeasureTheory
open scoped ComplexConjugate Kronecker ComplexOrder

/-- **Sec. III.C, Eqs. (76)-(84)** (arXiv:1301.2956v4, pp. 22-23; Cerf's Pauli-channel cloner).
Qubits `A, B, C`, `U_{m,n} = X^m Z^n` (`m, n ∈ {0,1}`), `|Ψ⁺⟩ = (|00⟩ + |11⟩)/√2`. For every unit
`ψ` and amplitudes `a_{α,β}` with `Σ|a|² = 1`, and `b_{m,n} = (1/2)Σ_{α,β}(−1)^{αn−βm} a_{α,β}` (79):
(77) `|ψ⟩_A|Ψ⁺⟩_{BC} = (1/2)Σ_{m,n}(I ⊗ U_{m,−n} ⊗ U_{m,n})|Ψ⁺⟩_{AB}|ψ⟩_C`;
(78) `Σ_{α,β} a_{α,β}(U_{α,β} ⊗ U_{α,−β} ⊗ I)|ψ⟩_A|Ψ⁺⟩_{BC} = Σ_{m,n} b_{m,n}(I ⊗ U_{m,−n} ⊗ U_{m,n})|Ψ⁺⟩_{AB}|ψ⟩_C`
with `Σ|b|² = 1`; (80)-(81) `ρ_A = Σ|a_{α,β}|² U_{α,β}|ψ⟩⟨ψ|U†_{α,β}`,
`ρ_C = Σ|b_{m,n}|² U_{m,n}|ψ⟩⟨ψ|U†_{m,n}`; and (82)-(84): if every `a_{α,β} = 1/2`, then
`b_{0,0} = 1`, `b_{0,1} = b_{1,0} = b_{1,1} = 0`, `ρ_A = I/2` and `ρ_C = |ψ⟩⟨ψ|`. -/
theorem eq_84 (ψ : Fin 2 → ℂ) (hψ : IsUnitVec ψ) (a : Fin 2 → Fin 2 → ℂ)
    (ha : ∑ m, ∑ n, ‖a m n‖ ^ 2 = 1) :
    let U := gpauli 2
    let Φ := bell 2 0 0
    let b : Fin 2 → Fin 2 → ℂ := fun m n =>
      (1 / 2 : ℂ) * ∑ α : Fin 2, ∑ β : Fin 2, (-1 : ℂ) ^ ((α : ℕ) * (n : ℕ) + (β : ℕ) * (m : ℕ)) * a α β
    let inA : (Fin 2 × Fin 2) × Fin 2 → ℂ := fun p => ψ p.1.1 * Φ (p.1.2, p.2)
    let inC : (Fin 2 × Fin 2) × Fin 2 → ℂ := fun p => Φ p.1 * ψ p.2
    let out := (∑ α : Fin 2, ∑ β : Fin 2, a α β • ((U α β ⊗ₖ U α (-β)) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))) *ᵥ inA
    let ρA := QAlgorithms.traceRight (QAlgorithms.traceRight (ketbra out out))
    let ρC := QAlgorithms.traceLeft (ketbra out out)
    inA = (1 / 2 : ℂ) •
      ((∑ m, ∑ n, (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ U m (-n)) ⊗ₖ U m n)) *ᵥ inC) ∧
    out = (∑ m, ∑ n, b m n • (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ U m (-n)) ⊗ₖ U m n)) *ᵥ inC ∧
    ∑ m, ∑ n, ‖b m n‖ ^ 2 = 1 ∧
    ρA = ∑ α : Fin 2, ∑ β : Fin 2, ((‖a α β‖ ^ 2 : ℝ) : ℂ) • (U α β * ketbra ψ ψ * (U α β)ᴴ) ∧
    ρC = ∑ m, ∑ n, ((‖b m n‖ ^ 2 : ℝ) : ℂ) • (U m n * ketbra ψ ψ * (U m n)ᴴ) ∧
    ((∀ α β : Fin 2, a α β = 1 / 2) →
      b 0 0 = 1 ∧ b 0 1 = 0 ∧ b 1 0 = 0 ∧ b 1 1 = 0 ∧
      ρA = (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧ ρC = ketbra ψ ψ) := by sorry

end QCloneFan

-- Prove2me | Theorems.hex_7b.hex_f5.Thm_WitnessExpansion_lemma_6
-- name    : WitnessExpansion.lemma_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:53:32.226903+00:00
-- url     : https://prove2.me/theorems/7bf570d9-60c9-55f1-b882-cf0ce1bf8481
-- title:
--   Lemma 6 — coefficient data for the triangle witness $\tilde T$
-- statement:
--   For $n\ge1$, $d=2^n$: $t_k=\mathrm{Tr}(\tilde T^k)=d-2+(3-\sqrt3)^k$ (E54); $\nu_\lambda=\hat p_\lambda(\tilde T)$ are given by (E56) in terms of $t_1,\dots,t_4$; and $a_\lambda=\hat q_\lambda(\tilde T)$ are $a_{[4]}=\frac16(d^2+(7-4\sqrt3)d+86-48\sqrt3+\frac{800-464\sqrt3}d)$, $a_{[2,2]}=\frac13(d^2+(4-4\sqrt3)d+23-12\sqrt3+\frac{-70+40\sqrt3}d)$, $a_{[1,1,1,1]}=\frac16(d^2+(1-4\sqrt3)d-34+24\sqrt3+\frac{56-32\sqrt3}d)$, $a_{[3,1]}=a_{[2,1,1]}=0$ (E57).
--
--   Differences from the source:
--   - encoding: n-qubit triangle witness T = (I+X−Y+Z)/(1+√3) ⊗ |0^{n−1}⟩⟨0^{n−1}| (62) → n ≥ 1 (triangleOp n on qubit 0 and the last n−1 qubits); reason: T is only defined for n ≥ 1
--   - encoding: n-qubit Hilbert space, d = 2^n → basis Fin n → Fin 2 (published FermiCap.Gaussian.Qubits), qubit 0 the first factor; reason: relabelling of the computational basis
--   - encoding: (C^d)^{⊗4}, P^{(4)}_π, p_λ, q_λ, p̂_λ, q̂_λ, χ_λ, d_λ, D^±_λ → Fin 4 → Qubits n, permOp, pMom, qMom, pHat, qHat (character sums (E16)), chi (Table II), spechtDim, dPlus, dMinus (Table I); reason: the paper's definitions; π is any permutation of cycle type λ
--   - encoding: real-valued identity → stated in ℂ (real quantities cast); reason: the right-hand side is a sum of complex traces that is real; equality in ℂ is the same statement
-- source:
--   arXiv:2606.27105v1, Lemma 6, p. 43

import Mathlib
import Definitions.hex_39.hex_ff.Def_WitnessExpansion_Qubit

set_option autoImplicit false

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped ComplexOrder Kronecker

noncomputable section

namespace WitnessExpansion

open FermiCap.Gaussian Part4


/-- **Lemma 6** (coefficient data for `T̃`), arXiv:2606.27105v1, p. 43. For `n ≥ 1`, `d = 2^n`, the
moments of `T̃` are `t_k = Tr(T̃^k) = d − 2 + (3−√3)^k` (E54); `ν_λ = p̂_λ(T̃)` are given by (E56) in
terms of `t_1, …, t_4`, and `a_λ = q̂_λ(T̃)` by (E57):
`a_[4] = (d² + (7−4√3)d + 86 − 48√3 + (800−464√3)/d)/6`,
`a_[2,2] = (d² + (4−4√3)d + 23 − 12√3 + (−70+40√3)/d)/3`,
`a_[1,1,1,1] = (d² + (1−4√3)d − 34 + 24√3 + (56−32√3)/d)/6`, `a_[3,1] = a_[2,1,1] = 0`. -/
theorem lemma_6 (n : ℕ) (hn : 1 ≤ n) :
    let d : ℂ := (2 : ℂ) ^ n
    let s : ℂ := (Real.sqrt 3 : ℂ)
    let t : ℕ → ℂ := fun k => d - 2 + (3 - s) ^ k
    (∀ k : ℕ, 1 ≤ k → (triangleStd n ^ k).trace = t k) ∧
    pHat p4 (triangleStd n) =
      (t 1 ^ 4 + 6 * t 1 ^ 2 * t 2 + 3 * t 2 ^ 2 + 8 * t 1 * t 3 + 6 * t 4) / 24 ∧
    pHat p31 (triangleStd n) = (t 1 ^ 4 + 2 * t 1 ^ 2 * t 2 - t 2 ^ 2 - 2 * t 4) / 8 ∧
    pHat p22 (triangleStd n) = (t 1 ^ 4 + 3 * t 2 ^ 2 - 4 * t 1 * t 3) / 12 ∧
    pHat p211 (triangleStd n) = (t 1 ^ 4 - 2 * t 1 ^ 2 * t 2 - t 2 ^ 2 + 2 * t 4) / 8 ∧
    pHat p1111 (triangleStd n) =
      (t 1 ^ 4 - 6 * t 1 ^ 2 * t 2 + 3 * t 2 ^ 2 + 8 * t 1 * t 3 - 6 * t 4) / 24 ∧
    qHat p4 (triangleStd n) =
      (d ^ 2 + (7 - 4 * s) * d + 86 - 48 * s + (800 - 464 * s) / d) / 6 ∧
    qHat p22 (triangleStd n) =
      (d ^ 2 + (4 - 4 * s) * d + 23 - 12 * s + (-70 + 40 * s) / d) / 3 ∧
    qHat p1111 (triangleStd n) =
      (d ^ 2 + (1 - 4 * s) * d - 34 + 24 * s + (56 - 32 * s) / d) / 6 ∧
    qHat p31 (triangleStd n) = 0 ∧
    qHat p211 (triangleStd n) = 0 := by sorry

end WitnessExpansion

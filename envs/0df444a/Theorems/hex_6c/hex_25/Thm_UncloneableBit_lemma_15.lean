-- Prove2me | Theorems.hex_6c.hex_25.Thm_UncloneableBit_lemma_15
-- name    : UncloneableBit.lemma_15
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:56:12.407611+00:00
-- url     : https://prove2.me/theorems/6c25ebf4-9316-5e91-bdd7-922d0d522177
-- title:
--   Lemma 15: $\sum_b\langle\psi|A_b\otimes B_b\otimes C_b|\psi\rangle\le\frac12+\frac{2n^2}d$ for $|\psi\rangle=\sum_ic_i|\phi^+\rangle_{AB_i}\otimes|\psi_i\rangle$
-- statement:
--   Let $d=2k\ge2$, $n\in\mathbb N$, let $A,B_1,\dots,B_n$ be copies of the register $\{0,1\}\times[k]$, $B'$ and $C$ arbitrary finite registers, $|\psi_i\rangle\in H_{\hat B_iB'C}$ unit vectors ($\hat B_i$ the registers $B_j$, $j\ne i$), $c_i\in\mathbb C$, and suppose $|\psi\rangle=\sum_{i=1}^nc_i|\phi^+\rangle_{AB_i}\otimes|\psi_i\rangle_{\hat B_iB'C}$ is a unit vector. For POVMs $\{B_0,B_1\}$ on $H_{B_1\cdots B_nB'}$ and $\{C_0,C_1\}$ on $H_C$: $\sum_{b=0}^1\langle\psi|A_b\otimes B_b\otimes C_b|\psi\rangle\le\frac12+\frac{2n^2}d$.
--
--   Differences from the source:
--   - generalization: H_A, H_{B_1}, …, H_{B_n} of dimension d = 2^n (the same n as the number of registers) → any even d = 2k ≥ 2 and any number n of registers, independent; reason: d = 2^n is a special case; Theorem 16 applies the lemma with m or n + 1 registers and an unrelated d, so the printed tie is a notational slip
--   - encoding: ⟨ψ|A_b ⊗ B_b ⊗ C_b|ψ⟩ → the real part of star ψ ⬝ᵥ ((A_b ⊗ₖ (B_b ⊗ₖ C_b)) *ᵥ ψ) on A × ((Fin n → A) × B') × C; reason: the operator is positive semidefinite, so the matrix element is real; the register B_1⋯B_n is Fin n → A and B̂_i is {j // j ≠ i} → A
-- source:
--   Bhattacharyya, Broadbent and Culf, arXiv:2603.08916v2, Lemma 15, p. 14

import Mathlib
import Definitions.hex_bf.hex_90.Def_UncloneableBit_Quantum

set_option autoImplicit false

open Matrix ComplexOrder Kronecker MeasureTheory QAdvFew.PoQOracle.Supplement

namespace UncloneableBit

/-- Lemma 15, arXiv:2603.08916v2, p. 14: let `H_A, H_{B_1}, …, H_{B_n}` be `d`-dimensional
(`d = 2k`, each the register `{0,1} × [k]`), `H_{B'}`, `H_C` arbitrary finite-dimensional, and for
`i = 1, …, n` let `|ψ_i⟩ ∈ H_{B̂_iB'C}` be unit vectors, `B̂_i` the registers `B_j`, `j ≠ i`.
Let `|ψ⟩ = ∑_i c_i |ϕ⁺⟩_{AB_i} ⊗ |ψ_i⟩_{B̂_iB'C}` be a unit vector, and `{B_0, B_1}`, `{C_0, C_1}`
POVMs on `H_{B_1⋯B_nB'}` and `H_C`. Then `∑_b ⟨ψ|A_b ⊗ B_b ⊗ C_b|ψ⟩ ≤ 1/2 + 2n²/d`. -/
theorem lemma_15 (k : ℕ) (hk : 1 ≤ k) (n : ℕ) {B' C : Type} [Fintype B'] [DecidableEq B']
    [Fintype C] [DecidableEq C] (coef : Fin n → ℂ)
    (ψs : (i : Fin n) → ({j : Fin n // j ≠ i} → Fin 2 × Fin k) × B' × C → ℂ)
    (hψs : ∀ i, IsUnitVec (ψs i))
    (ψ : (Fin 2 × Fin k) × ((Fin n → Fin 2 × Fin k) × B') × C → ℂ)
    (hψdef : ∀ a bs b' c, ψ (a, (bs, b'), c) =
      ∑ i, coef i * phiPlus (Fin 2 × Fin k) (a, bs i) * ψs i (fun j => bs j.1, b', c))
    (hψ : IsUnitVec ψ)
    (Bp : Fin 2 → Matrix ((Fin n → Fin 2 × Fin k) × B') ((Fin n → Fin 2 × Fin k) × B') ℂ)
    (Cp : Fin 2 → Matrix C C ℂ) (hB : IsPOVM Bp) (hC : IsPOVM Cp) :
    ∑ b : Fin 2, (star ψ ⬝ᵥ ((Abit k b ⊗ₖ (Bp b ⊗ₖ Cp b)) *ᵥ ψ)).re ≤
      1 / 2 + 2 * (n : ℝ) ^ 2 / ((2 * k : ℕ) : ℝ) := by sorry

end UncloneableBit

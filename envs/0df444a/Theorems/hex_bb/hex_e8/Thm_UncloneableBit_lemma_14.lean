-- Prove2me | Theorems.hex_bb.hex_e8.Thm_UncloneableBit_lemma_14
-- name    : UncloneableBit.lemma_14
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:56:32.994484+00:00
-- url     : https://prove2.me/theorems/bbe8d488-e464-594f-9d70-c5e0ec9902a8
-- title:
--   Lemma 14: $|(\langle\phi^+|_{AB}\otimes\langle\psi|)(A_b\otimes P\otimes Q)(|\phi^+\rangle_{AC}\otimes|\psi'\rangle)|\le1/d$
-- statement:
--   Let $d=2k\ge2$ and let $A$, $B$, $C$ be copies of the register $\{0,1\}\times[k]$ (so $\dim H_A=\dim H_B=\dim H_C=d$), $B'$, $C'$ arbitrary finite registers, $|\psi\rangle\in H_{B'CC'}$ and $|\psi'\rangle\in H_{BB'C'}$ unit vectors, $P\in B(H_{BB'})$ and $Q\in B(H_{CC'})$ positive semidefinite with operator norm $\le1$, $b\in\{0,1\}$ and $A_b=|b\rangle\langle b|\otimes I$. Then $\big|(\langle\phi^+|_{AB}\otimes\langle\psi|_{B'CC'})(A_b\otimes P\otimes Q)(|\phi^+\rangle_{AC}\otimes|\psi'\rangle_{BB'C'})\big|\le\frac1d$.
--
--   Differences from the source:
--   - generalization: H_A, H_B, H_C of dimension d = 2^n → any even d = 2k ≥ 2; reason: the proof uses only the splitting A = {0,1} × [d/2]; d = 2^n is the case k = 2^{n−1}, and Theorem 16 applies the lemma with an unrelated d
--   - encoding: the matrix element on H_A ⊗ H_B ⊗ H_{B'} ⊗ H_C ⊗ H_{C'} → the explicit sum over the computational bases of A, B, B', C, C' (bra and ket indices); reason: the same number written in coordinates; |ϕ⁺⟩ = d^{−1/2} ∑_a |aa⟩
-- source:
--   Bhattacharyya, Broadbent and Culf, arXiv:2603.08916v2, Lemma 14, p. 13

import Mathlib
import Definitions.hex_bf.hex_90.Def_UncloneableBit_Quantum

set_option autoImplicit false

open Matrix ComplexOrder Kronecker MeasureTheory QAdvFew.PoQOracle.Supplement

namespace UncloneableBit

/-- Lemma 14, arXiv:2603.08916v2, p. 13: let `H_A, H_B, H_C` be `d`-dimensional (`d = 2k`, each the
register `{0,1} × [k]`), `H_{B'}`, `H_{C'}` arbitrary finite-dimensional, `|ψ⟩ ∈ H_{B'CC'}` and
`|ψ'⟩ ∈ H_{BB'C'}` unit vectors, `P ∈ B(H_{BB'})`, `Q ∈ B(H_{CC'})` positive semidefinite of
operator norm `≤ 1`, and `A_b = |b⟩⟨b| ⊗ I`. Then
`|(⟨ϕ⁺|_{AB} ⊗ ⟨ψ|_{B'CC'})(A_b ⊗ P ⊗ Q)(|ϕ⁺⟩_{AC} ⊗ |ψ'⟩_{BB'C'})| ≤ 1/d`. The matrix element is
written out over the computational bases of `A, B, B', C, C'`. -/
theorem lemma_14 (k : ℕ) (hk : 1 ≤ k) {B' C' : Type} [Fintype B'] [DecidableEq B'] [Fintype C']
    [DecidableEq C'] (ψ : B' × (Fin 2 × Fin k) × C' → ℂ) (ψ' : (Fin 2 × Fin k) × B' × C' → ℂ)
    (hψ : IsUnitVec ψ) (hψ' : IsUnitVec ψ')
    (P : Matrix ((Fin 2 × Fin k) × B') ((Fin 2 × Fin k) × B') ℂ)
    (Q : Matrix ((Fin 2 × Fin k) × C') ((Fin 2 × Fin k) × C') ℂ)
    (hP : P.PosSemidef) (hPn : opNorm P ≤ 1) (hQ : Q.PosSemidef) (hQn : opNorm Q ≤ 1)
    (b : Fin 2) :
    ‖∑ a : Fin 2 × Fin k, ∑ xB : Fin 2 × Fin k, ∑ xB' : B', ∑ xC : Fin 2 × Fin k, ∑ xC' : C',
      ∑ a' : Fin 2 × Fin k, ∑ yB : Fin 2 × Fin k, ∑ yB' : B', ∑ yC : Fin 2 × Fin k, ∑ yC' : C',
        star (phiPlus (Fin 2 × Fin k) (a, xB) * ψ (xB', xC, xC')) *
          (Abit k b a a' * P (xB, xB') (yB, yB') * Q (xC, xC') (yC, yC')) *
          (phiPlus (Fin 2 × Fin k) (a', yC) * ψ' (yB, yB', yC'))‖ ≤
      1 / ((2 * k : ℕ) : ℝ) := by sorry

end UncloneableBit

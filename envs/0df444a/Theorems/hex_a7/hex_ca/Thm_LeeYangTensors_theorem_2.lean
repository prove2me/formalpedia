-- Prove2me | Theorems.hex_a7.hex_ca.Thm_LeeYangTensors_theorem_2
-- name    : LeeYangTensors.theorem_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:46:14.639659+00:00
-- url     : https://prove2.me/theorems/a7ca584e-ef69-5c4a-ae44-300ec5bf6642
-- title:
--   Theorem 2 (Suzuki-Fisher): symmetric tensors with dominant $\langle0^m|\psi\rangle$ are in $LY(1)$ (corrected: $\psi\neq0$)
-- statement:
--   Let $\psi\in(\mathbb C^2)^{\otimes m}$ be a nonzero tensor satisfying
--
--   $$
--   X^{\otimes m}|\psi\rangle=\pm|\psi^*\rangle \tag{6}
--   $$
--
--   for one fixed sign, and
--
--   $$
--   |\langle0^m|\psi\rangle|\ge\frac14\sum_{y\in\{0,1\}^m}|\langle y|\psi\rangle| . \tag{7}
--   $$
--
--   Then $\psi\in LY(1)$.
--
--   This is an easy-to-check sufficient condition for radius one; applied to Choi matrices and Trotter gates it yields the Lee-Yang property of Pauli channels (Theorem 3) and of Suzuki-Fisher Gibbs states (Fact 1).
--
--   **Formalization Note** The sign is a parameter $\sigma$ with $\sigma=1\lor\sigma=-1$, and (6) reads $\psi_{\bar x}=\sigma\,\psi_x^*$ for all $x$.
--
--   Differences from the source:
--   - correction: ψ ∈ (C²)^{⊗m} with (6) and (7) → additionally ψ ≠ 0; reason: ψ = 0 satisfies (6) and (7) but f_0 ≡ 0, so 0 ∉ LY(1); excluded case: ψ = 0 only (for ψ ≠ 0, (7) already forces ⟨0^m|ψ⟩ ≠ 0)
--   - encoding: X^{⊗m}|ψ⟩ = ±|ψ*⟩ → ∃ fixed σ ∈ {1, −1}, ψ (flipBits x) = σ * conj (ψ x) for all x; reason: componentwise form of (6)
-- source:
--   Wong, Bravyi, Gosset, Liu, Lee-Yang tensors and Hamiltonian complexity, arXiv:2602.03605v1, Theorem 2 (Suzuki-Fisher 1971 [14]), Eqs. (6)-(7), p. 5; proof in Appendix B, pp. 32-34

import Mathlib
import Definitions.hex_d7.hex_0b.Def_LeeYangTensors_Basic

open ComplexConjugate

namespace LeeYangTensors

theorem theorem_2 {m : ℕ} (ψ : Tensor m) (hψ : ψ ≠ 0) (σ : ℂ) (hσ : σ = 1 ∨ σ = -1)
    (h6 : ∀ x, ψ (flipBits x) = σ * conj (ψ x))
    (h7 : (1 / 4 : ℝ) * ∑ y, ‖ψ y‖ ≤ ‖ψ 0‖) :
    IsLY 1 ψ := by sorry

end LeeYangTensors

-- Prove2me | Theorems.hex_75.hex_78.Thm_TakeokaWildeNoise_pauli_erasure_env_param
-- name    : TakeokaWildeNoise.pauli_erasure_env_param
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:23:09.386941+00:00
-- url     : https://prove2.me/theorems/75785cbd-29c8-51f8-af61-7d918998c1d3
-- title:
--   Pauli and erasure channels are environment-parametrized (p. 7)
-- statement:
--   1. For every $d$ and every probability vector $p$ on the $d^2$ Weyl–Heisenberg operators $U^i$ of $\mathbb C^d$, the operator $\sum_iU^i_A\otimes|i\rangle\langle i|_E$ is unitary, and for every operator $L$
--   $$\sum_ip_iU^iLU^{i\dagger}=\operatorname{Tr}_E\Big\{\Big(\sum_iU^i\otimes|i\rangle\langle i|\Big)\Big(L\otimes\sum_ip_i|i\rangle\langle i|\Big)\Big(\sum_iU^i\otimes|i\rangle\langle i|\Big)^\dagger\Big\}.$$
--   2. For every $d$ and every probability vector $(p_0,p_1)$, let $A=E_2=\mathbb C^d\oplus\mathbb C|e\rangle$ and $E_1=\mathbb C^2$. Then $U=|0\rangle\langle0|_{E_1}\otimes I_{AE_2}+|1\rangle\langle1|_{E_1}\otimes\mathrm{SWAP}_{AE_2}$ is unitary, and for every operator $L$ on $A$
--   $$\operatorname{Tr}_{E_1E_2}\Big\{U\Big(L\otimes\big(\textstyle\sum_ip_i|i\rangle\langle i|_{E_1}\otimes|e\rangle\langle e|_{E_2}\big)\Big)U^\dagger\Big\}=p_0L+p_1\operatorname{Tr}(L)\,|e\rangle\langle e|.$$
--   This is the erasure channel, with output on the $A$ register.
--
--   Differences from the source:
--   - reading: U^i_A a Pauli operator, d²−1 ≥ i ≥ 0 → the Weyl–Heisenberg operators X^aZ^b on ℂ^d, (a, b) ∈ Fin d × Fin d; reason: the standard d-dimensional Pauli operators (the qubit Pauli matrices up to phases for d = 2); phases do not change U^i ρ U^i†
--   - reading: erasure dilation: output register and embedding of A not named → A = E₂ = ℂ^d ⊕ ℂ|e⟩ (Option (Fin d), none = |e⟩), output B = the A register, E′ = E₁ ⊗ E₂ traced out; reason: after the swap the input sits in E₂ and A holds |e⟩; this is the only reading under which the dilation gives the erasure channel
--   - generalization: erasure channel on inputs on ℂ^d → the identity for every operator L on ℂ^d ⊕ ℂ|e⟩; reason: it contains the inputs supported on ℂ^d, where p₀L + p₁Tr(L)|e⟩⟨e| is the erasure channel
-- source:
--   M. Takeoka, M. M. Wilde, Optimal estimation and discrimination of excess noise in thermal and amplifier channels, arXiv:1611.09165v1, Pauli and erasure channels are environment-parametrized (p. 7), p. 7

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_17.hex_43.Def_QAlgorithms_Papers_Independent_Frontier18_P01
import Definitions.hex_20.hex_51.Def_TakeokaWildeNoise_PauliErasure

open QAlgorithms.Papers.Independent.Dependency50.P33 (productCoeff)
open QAlgorithms.Papers.Independent.Frontier18.P01 (traceSecond)

namespace TakeokaWildeNoise

/-- Pauli and erasure channels are environment-parametrized (arXiv:1611.09165v1, p. 7):

1. for every `d` and every probability vector `p` on the `d²` Weyl–Heisenberg operators `Uⁱ` of
   `ℂ^d`, the operator `∑ᵢ Uⁱ_A ⊗ |i⟩⟨i|_E` is unitary and the Pauli channel satisfies
   `∑ᵢ pᵢ Uⁱ L Uⁱ† = Tr_E{(∑ᵢ Uⁱ ⊗ |i⟩⟨i|)(L ⊗ ∑ᵢ pᵢ|i⟩⟨i|)(∑ᵢ Uⁱ ⊗ |i⟩⟨i|)†}` for every operator `L`;
2. for every `d` and every probability vector `(p₀, p₁)`, with `A = E₂ = ℂ^d ⊕ ℂ|e⟩` and
   `E₁ = ℂ²`, the operator `U = |0⟩⟨0|_{E₁} ⊗ I_{AE₂} + |1⟩⟨1|_{E₁} ⊗ SWAP_{AE₂}` is unitary and
   `Tr_{E₁E₂}{U(L ⊗ (∑ᵢ pᵢ|i⟩⟨i|_{E₁} ⊗ |e⟩⟨e|_{E₂}))U†} = p₀ L + p₁ Tr(L) |e⟩⟨e|` (the erasure
   channel, output on the `A` register) for every operator `L`. -/
theorem pauli_erasure_env_param :
    (∀ (d : ℕ) (p : Fin d × Fin d → ℝ), (∀ i, 0 ≤ p i) → ∑ i, p i = 1 →
      (pauliCtrl d).conjTranspose * pauliCtrl d = 1 ∧
      pauliCtrl d * (pauliCtrl d).conjTranspose = 1 ∧
      ∀ L : Matrix (Fin d) (Fin d) ℂ,
        pauliChannel p L =
          traceSecond (pauliCtrl d * productCoeff L (pauliEnvState p) *
            (pauliCtrl d).conjTranspose)) ∧
    (∀ (d : ℕ) (p : Fin 2 → ℝ), (∀ i, 0 ≤ p i) → p 0 + p 1 = 1 →
      (erasureUnitary d).conjTranspose * erasureUnitary d = 1 ∧
      erasureUnitary d * (erasureUnitary d).conjTranspose = 1 ∧
      ∀ L : Matrix (Option (Fin d)) (Option (Fin d)) ℂ,
        erasureChannel p L =
          traceSecond (erasureUnitary d * productCoeff L (erasureEnvState p) *
            (erasureUnitary d).conjTranspose)) := by sorry

end TakeokaWildeNoise

-- Prove2me | Theorems.hex_8e.hex_22.Thm_EisertEntQIT_Negativity_remark_2_2
-- name    : EisertEntQIT.Negativity.remark_2_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:07:28.510317+00:00
-- url     : https://prove2.me/theorems/8e229a6a-d641-516e-bf2e-eda1a54ccb6a
-- title:
--   Remark 2.2 — for two qubits $E_N(\sigma)=2\max\{-\lambda_4,0\}$, $\lambda_4$ the smallest eigenvalue of $\sigma^{T_B}$
-- statement:
--   Let $\mathcal H=\mathbb C^2\otimes\mathbb C^2$. For every state $\sigma\in\mathcal S(\mathcal H)$,
--   $$E_N(\sigma)=2\max\{-\lambda_4,0\},$$
--   where $\lambda_1\ge\lambda_2\ge\lambda_3\ge\lambda_4$ are the ordered eigenvalues of $\sigma^{T_B}$, so $\lambda_4$ is the smallest.
--
--   Differences from the source:
--   - encoding: $\lambda_4$, the smallest eigenvalue of $\sigma^{T_B}$ → the entry of index $3$ of the antitone (decreasing) eigenvalue list `eigenvalues₀` of the Hermitian matrix $\sigma^{T_B}$; reason: 0-based indexing of the same ordered list.
-- source:
--   Eisert, Entanglement in Quantum Information Theory, arXiv:quant-ph/0610253v1, Remark 2.2, p. 25

import Mathlib
import Definitions.hex_a8.hex_45.Def_EisertEntQIT_Negativity_Basic
import Definitions.hex_0f.hex_8f.Def_EisertEntQIT_Negativity_negativity

set_option autoImplicit false

namespace EisertEntQIT.Negativity

/-- **Remark 2.2** (Eisert, arXiv:quant-ph/0610253v1, p. 25). For every two-qubit state `σ`,
`E_N(σ) = 2 max{−λ₄, 0}`, where `λ₁ ≥ λ₂ ≥ λ₃ ≥ λ₄` are the ordered eigenvalues of `σ^{T_B}`
(`λ₄` is the entry of index `3` of the antitone list `eigenvalues₀`). -/
theorem remark_2_2 (σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (hσ : IsState σ) :
    negativity σ =
      2 * max (-(partialTransposeB_isHermitian hσ.1.1).eigenvalues₀ ⟨3, by decide⟩) 0 := by sorry

end EisertEntQIT.Negativity

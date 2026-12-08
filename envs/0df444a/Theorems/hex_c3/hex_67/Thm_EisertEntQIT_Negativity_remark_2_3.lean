-- Prove2me | Theorems.hex_c3.hex_67.Thm_EisertEntQIT_Negativity_remark_2_3
-- name    : EisertEntQIT.Negativity.remark_2_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:07:32.778297+00:00
-- url     : https://prove2.me/theorems/c36745b7-d1d4-5d25-a38d-3c98c842082a
-- title:
--   Remark 2.3 — for two-qubit pure states and Werner states the negativity equals the concurrence
-- statement:
--   Let $\mathcal H=\mathbb C^2\otimes\mathbb C^2$, and let $\sigma$ be either a pure state $|\psi\rangle\langle\psi|$ ($\|\psi\|=1$) or a Werner state $\rho_W=\lambda|\psi^-\rangle\langle\psi^-|+(1-\lambda)\mathbb 1/4$ with $\lambda\in[0,1]$. Then $E_N(\sigma)=E_C(\sigma)$, where $E_C(\sigma)=\max\{0,\mu_1-\mu_2-\mu_3-\mu_4\}$ with $\mu_1\ge\dots\ge\mu_4$ the ordered eigenvalues of $(\sqrt\sigma\,\tilde\sigma\sqrt\sigma)^{1/2}$.
--
--   Differences from the source:
--   - encoding: ordered eigenvalues $\mu_1\ge\mu_2\ge\mu_3\ge\mu_4$ → entries $0,1,2,3$ of Mathlib's antitone list `eigenvalues₀`; reason: 0-based indexing of the same ordered list.
-- source:
--   Eisert, Entanglement in Quantum Information Theory, arXiv:quant-ph/0610253v1, Remark 2.3, p. 26

import Mathlib
import Definitions.hex_a8.hex_45.Def_EisertEntQIT_Negativity_Basic
import Definitions.hex_0f.hex_8f.Def_EisertEntQIT_Negativity_negativity
import Definitions.hex_40.hex_13.Def_EisertEntQIT_Negativity_Concurrence

set_option autoImplicit false

namespace EisertEntQIT.Negativity

/-- **Remark 2.3** (Eisert, arXiv:quant-ph/0610253v1, p. 26). For a two-qubit state `σ` that is
either a pure state or a Werner state, the negativity equals the concurrence:
`E_N(σ) = E_C(σ)`. -/
theorem remark_2_3 (σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hσ : IsPureState σ ∨ IsWernerState σ) :
    negativity σ = concurrence σ := by sorry

end EisertEntQIT.Negativity

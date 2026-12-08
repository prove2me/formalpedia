-- Prove2me | Theorems.hex_aa.hex_b5.Thm_CatalyticQEC_theorem_1_2
-- name    : CatalyticQEC.theorem_1_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:55:34.512762+00:00
-- url     : https://prove2.me/theorems/aab5ceeb-e891-5e96-b5ab-20dc10148f11
-- title:
--   Theorem 1.2 — every symplectomorphism Υ is implemented by a unitary U_Υ: [N_{Υ(u)}] = [U_Υ N_u U_Υ^{−1}]
-- statement:
--   For every symplectomorphism $\Upsilon$ of $(\mathbb Z_2)^{2n}$ (a linear isomorphism with $\Upsilon(u)\odot\Upsilon(v)^T=u\odot v^T$) there is a unitary $U_\Upsilon$ on $n$ qubits such that $[N_{\Upsilon(u)}]=[U_\Upsilon N_uU_\Upsilon^{-1}]$ for all $u\in(\mathbb Z_2)^{2n}$.
--
--   Differences from the source:
--   - encoding: U_Υ^{−1} → star U (conjugate transpose); reason: U is unitary
-- source:
--   arXiv:quant-ph/0608027v2, Theorem 1.2, p. 7

import Mathlib
import Definitions.hex_63.hex_02.Def_CatalyticQEC_Symplectic
import Definitions.hex_a1.hex_e0.Def_CatalyticQEC_Pauli

/-!
Brun, Devetak, Hsieh, *Catalytic quantum error correction*, arXiv:quant-ph/0608027v2, Theorem 1.2 (p. 7).
-/

set_option autoImplicit false

open Matrix
open scoped BigOperators Kronecker

namespace CatalyticQEC

/-- **Theorem 1.2** (p. 7). For every symplectomorphism `Υ` of `(Z₂)^{2n}` there is a unitary `U_Υ` on
`n` qubits with `[N_{Υ(u)}] = [U_Υ N_u U_Υ^{-1}]` for all `u`. -/
theorem theorem_1_2 (n : ℕ) (Υ : SympVec (Fin n) ≃ₗ[ZMod 2] SympVec (Fin n))
    (hΥ : IsSymplectomorphism Υ) :
    ∃ U ∈ Matrix.unitaryGroup (Bits (Fin n)) ℂ,
      ∀ u : SympVec (Fin n), PhaseEq (pauliN (Υ u)) (U * pauliN u * star U) := by sorry

end CatalyticQEC

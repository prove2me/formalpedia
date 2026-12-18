-- Prove2me | Theorems.hex_a2.hex_a5.Thm_OracleDistill_corollary_8_2
-- name    : OracleDistill.corollary_8_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:43:05.876598+00:00
-- url     : https://prove2.me/theorems/a2a5af02-db8b-5f48-aba1-9906da955437
-- title:
--   Corollary 8.2 — stage 1 on i.i.d. depolarizing noise after a diagonal unitary gives i.i.d. dephasing at 2p/3
-- statement:
--   (Stage 1 for i.i.d. depolarizing noise after a diagonal unitary; arXiv:2609.31596v1, Corollary 8.2, p. 35). Let `U` be a unitary on the `n + m` oracle qubits that is diagonal in the computational basis, `U(·) = U(·)U†`, and let `p ∈ [0, 1]`. Encode all `n + m` qubits, including the response register, with the repetition code. Then `Rec_rep^{⊗(n+m)} ∘ ((D_p^{⊗(n+m)} ∘ U) ⊗ I) ∘ Enc_rep^{⊗(n+m)} = (D^Z_{2p/3})^{⊗(n+m)} ∘ U` (B12), where `(D_p^{⊗(n+m)} ∘ U) ⊗ I` acts on the third qubit of each code block and identity on the rest.
--
--   Differences from the source:
--   - encoding: U a unitary diagonal in the computational basis → U ∈ unitaryGroup with U i j = 0 for i ≠ j; reason: same instances
-- source:
--   R. Shen and S. Choi, Oracle Distillation, arXiv:2609.31596v1, Corollary 8.2, p. 35

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_a1.hex_3c.Def_OracleDistill_Oracles

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

namespace OracleDistill

attribute [local instance] Classical.propDecidable

/-- **Corollary 8.2** (Stage 1 for i.i.d. depolarizing noise after a diagonal unitary;
arXiv:2609.31596v1, Corollary 8.2, p. 35). Let `U` be a unitary on the `n + m` oracle qubits that is
diagonal in the computational basis, `U(·) = U(·)U†`, and let `p ∈ [0, 1]`. Encode all `n + m`
qubits, including the response register, with the repetition code. Then
`Rec_rep^{⊗(n+m)} ∘ ((D_p^{⊗(n+m)} ∘ U) ⊗ I) ∘ Enc_rep^{⊗(n+m)} = (D^Z_{2p/3})^{⊗(n+m)} ∘ U` (B12),
where `(D_p^{⊗(n+m)} ∘ U) ⊗ I` acts on the third qubit of each code block and identity on the rest. -/
theorem corollary_8_2 (n m : ℕ) (U : Matrix (Bits n × Bits m) (Bits n × Bits m) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Bits n × Bits m) ℂ) (hdiag : ∀ i j, i ≠ j → U i j = 0)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    stage1All n m (iidOn (depol p) n m ∘ₗ conjChan U) =
      iidOn (dephase (2 * p / 3)) n m ∘ₗ conjChan U := by sorry

end OracleDistill

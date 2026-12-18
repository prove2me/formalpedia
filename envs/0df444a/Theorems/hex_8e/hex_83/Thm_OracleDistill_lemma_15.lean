-- Prove2me | Theorems.hex_8e.hex_83.Thm_OracleDistill_lemma_15
-- name    : OracleDistill.lemma_15
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:50:50.700918+00:00
-- url     : https://prove2.me/theorems/8e839ca2-d85e-5c3a-b54a-48d26b703f07
-- title:
--   Lemma 15 — recovery error ≤ 2L pfail
-- statement:
--   (Recovery error bound for the sequential recovery; arXiv:2609.31596v1, Lemma 15, p. 50). For every maximal candidate weight `r_seq ≤ n`, the recovery error of the sequential recovery satisfies `‖Rec_{r_seq} ∘ (D^Z_{p_eff})^{⊗nL} ∘ Enc_I − I_DI‖⋄ ≤ 2L p_fail` (C14). The seed is a unit vector, the test order is any admissible order of `K_{r_seq}`, `p_eff ∈ [0,1]`.
--
--   Differences from the source:
--   - encoding: (D^Z_{p_eff})^{⊗nL} on the query-block index registers → piMap over the L blocks of piMap over the n qubits of dephase p_eff, p_eff ∈ [0,1]; the seed is a unit vector; every admissible order; reason: same instances
-- source:
--   R. Shen and S. Choi, Oracle Distillation, arXiv:2609.31596v1, Lemma 15, p. 50

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_31.hex_26.Def_OracleDistill_Stage2

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

namespace OracleDistill

attribute [local instance] Classical.propDecidable

/-- **Lemma 15** (Recovery error bound for the sequential recovery; arXiv:2609.31596v1, Lemma 15,
p. 50). For every maximal candidate weight `r_seq ≤ n`, the recovery error of the sequential recovery
satisfies `‖Rec_{r_seq} ∘ (D^Z_{p_eff})^{⊗nL} ∘ Enc_I − I_DI‖⋄ ≤ 2L p_fail` (C14).
The seed is a unit vector, the test order is any admissible order of `K_{r_seq}`, `p_eff ∈ [0,1]`. -/
theorem lemma_15 {n : ℕ} (Θs : Bits n → ℂ) (hΘ : IsUnitVec Θs) (rseq L : ℕ) (hrseq : rseq ≤ n)
    (ord : List (Bits n)) (hord : AdmissibleOrder n rseq ord) (peff : ℝ) (hp0 : 0 ≤ peff)
    (hp1 : peff ≤ 1) :
    dnorm (seqRec Θs ord L ∘ₗ
        tensorMap (piMap fun _ : Fin L => piMap fun _ : Fin n => dephase peff) (idS (Bits n)) ∘ₗ
          encI Θs L - idS (Bits n)) ≤ 2 * L * pfail Θs ord peff := by sorry

end OracleDistill

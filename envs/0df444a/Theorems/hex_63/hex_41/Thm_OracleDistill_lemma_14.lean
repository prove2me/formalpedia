-- Prove2me | Theorems.hex_63.hex_41.Thm_OracleDistill_lemma_14
-- name    : OracleDistill.lemma_14
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:50:36.8345+00:00
-- url     : https://prove2.me/theorems/63416261-214e-5239-927d-34b182d54f09
-- title:
--   Lemma 14 — sequential recovery satisfies the recovery identity for r ≤ rseq ≤ n
-- statement:
--   (Sequential recovery satisfies the recovery identity; arXiv:2609.31596v1, Lemma 14, p. 46). For every maximal candidate weight `r_seq` with `r ≤ r_seq ≤ n`, the sequential recovery satisfies the recovery identity (B22), `Rec_{r_seq} ∘ E_I ∘ Enc_I = I_DI` (B67), for every channel `E_I` whose Kraus operators are linear combinations of `{Z^{e⃗} : e⃗ ∈ K_r^L}`. Standing assumption of Sec. B 2 (PDF 35): the query states satisfy the EOC for `r` errors. The sequential recovery uses any admissible order of `K_{r_seq}`.
--
--   Differences from the source:
--   - encoding: "the sequential recovery", candidates tested in nondecreasing weight with an arbitrary but fixed order within each weight → seqRec Θ_s ord L for every admissible order ord of K_{r_seq} (AdmissibleOrder); reason: the paper fixes one such order; the statement holds for each
--   - reading: the sequential recovery (B64), a composition of per-block quantum instruments with classical control → one CPTP map summing all measurement branches (seqKraus), all inverse encodings applied first; reason: reading R6 of the brief; the block operations commute because Z on DI commutes with the CNOTs it controls (proof of Lemma 14, PDF 46)
-- source:
--   R. Shen and S. Choi, Oracle Distillation, arXiv:2609.31596v1, Lemma 14, p. 46

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_31.hex_26.Def_OracleDistill_Stage2

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

namespace OracleDistill

attribute [local instance] Classical.propDecidable

/-- **Lemma 14** (Sequential recovery satisfies the recovery identity; arXiv:2609.31596v1, Lemma 14,
p. 46). For every maximal candidate weight `r_seq` with `r ≤ r_seq ≤ n`, the sequential recovery
satisfies the recovery identity (B22), `Rec_{r_seq} ∘ E_I ∘ Enc_I = I_DI` (B67), for every channel
`E_I` whose Kraus operators are linear combinations of `{Z^{e⃗} : e⃗ ∈ K_r^L}`.

Standing assumption of Sec. B 2 (PDF 35): the query states satisfy the EOC for `r` errors. The
sequential recovery uses any admissible order of `K_{r_seq}`. -/
theorem lemma_14 {n : ℕ} (Θs : Bits n → ℂ) (r rseq L : ℕ) (hr : r ≤ rseq) (hrseq : rseq ≤ n)
    (hEOC : EOC Θs r) (ord : List (Bits n)) (hord : AdmissibleOrder n rseq ord) :
    RecoveryIdentity Θs L r (seqRec Θs ord L) := by sorry

end OracleDistill

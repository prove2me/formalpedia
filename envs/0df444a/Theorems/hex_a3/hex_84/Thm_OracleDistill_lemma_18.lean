-- Prove2me | Theorems.hex_a3.hex_84.Thm_OracleDistill_lemma_18
-- name    : OracleDistill.lemma_18
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:51:04.10039+00:00
-- url     : https://prove2.me/theorems/a384e0e9-668b-53b6-9e89-2759f82d1188
-- title:
--   Lemma 18 — three-term error bound for i.i.d.-dephasing distillation
-- statement:
--   (Distillation error under i.i.d. dephasing; arXiv:2609.31596v1, Lemma 18, p. 54). If the recovery channel is the sequential recovery, `Rec_I = Rec_{r_seq}` with `r_seq ≤ n`, then the distilled oracle `Ô^iid_f` built from the i.i.d.-dephasing Boolean oracle `Õ^{iid,Z}_f` satisfies `‖Ô^iid_f − O_f‖⋄ ≤ 2 max_{x,y,τ∈T} ϵ_agg(x, y; f, τ) + 2L p_fail + 2p_atyp` (C29), with `p_eff = 2p_t(1 − p_t)` in `p_fail` (Eq. (C3)). The seed is a unit vector, `p_t ∈ [0, 1]` is the dephasing rate of the oracle, the threshold `w*` and the number of blocks `L` are arbitrary (maximum over an empty typical set read as `0`).
--
--   Differences from the source:
--   - encoding: max over x, y, τ ∈ T → ⨆ over x, y and the subtype of typical τ (0 if T is empty, which happens only for L = 0); reason: ϵ_agg ≥ 0, so the empty maximum read as 0 changes nothing
--   - encoding: Ô^iid_f, the stage 2 circuit on i.i.d.-dephasing oracle calls with rate p_t → stage2 Θ_s L w (seqRec …) (iidDephOracle p_t f) 0 0 for any threshold w and L, p_t ∈ [0,1], p_eff = 2p_t(1−p_t); reason: definition of Ô^iid_f (Sec. C 1, PDF 48)
-- source:
--   R. Shen and S. Choi, Oracle Distillation, arXiv:2609.31596v1, Lemma 18, p. 54

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_a1.hex_3c.Def_OracleDistill_Oracles
import Definitions.hex_31.hex_26.Def_OracleDistill_Stage2

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

namespace OracleDistill

attribute [local instance] Classical.propDecidable

/-- **Lemma 18** (Distillation error under i.i.d. dephasing; arXiv:2609.31596v1, Lemma 18, p. 54). If
the recovery channel is the sequential recovery, `Rec_I = Rec_{r_seq}` with `r_seq ≤ n`, then the
distilled oracle `Ô^iid_f` built from the i.i.d.-dephasing Boolean oracle `Õ^{iid,Z}_f` satisfies
`‖Ô^iid_f − O_f‖⋄ ≤ 2 max_{x,y,τ∈T} ϵ_agg(x, y; f, τ) + 2L p_fail + 2p_atyp` (C29), with
`p_eff = 2p_t(1 − p_t)` in `p_fail` (Eq. (C3)).
The seed is a unit vector, `p_t ∈ [0, 1]` is the dephasing rate of the oracle, the threshold `w*`
and the number of blocks `L` are arbitrary (maximum over an empty typical set read as `0`). -/
theorem lemma_18 {n m : ℕ} (Θs : Bits n → ℂ) (hΘ : IsUnitVec Θs) (rseq L : ℕ) (hrseq : rseq ≤ n)
    (ord : List (Bits n)) (hord : AdmissibleOrder n rseq ord) (pt : ℝ) (hpt0 : 0 ≤ pt)
    (hpt1 : pt ≤ 1) (w : ℝ) (f : Bits n → Bits m) :
    dnorm (stage2 Θs L w (seqRec Θs ord L) (iidDephOracle pt f) 0 0 - boolOracle f) ≤
      2 * (⨆ x : Bits n, ⨆ y : Bits m, ⨆ τ : {τ : Fin L → Bits m // IsTypical pt τ},
          epsAgg Θs L w f x y τ.1) +
        2 * L * pfail Θs ord (2 * pt * (1 - pt)) + 2 * patyp m L pt := by sorry

end OracleDistill

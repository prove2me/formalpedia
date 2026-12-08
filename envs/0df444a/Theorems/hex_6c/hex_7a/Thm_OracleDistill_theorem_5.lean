-- Prove2me | Theorems.hex_6c.hex_7a.Thm_OracleDistill_theorem_5
-- name    : OracleDistill.theorem_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:51:03.007849+00:00
-- url     : https://prove2.me/theorems/6c7ad886-9e68-51d3-82bd-1ed5f393b281
-- title:
--   Theorem 5 — exact circuit with O((n²M_rseq+m)L) gates and O((n+m)L) ancillas
-- statement:
--   (Gate and ancilla complexity of the two-stage protocol; arXiv:2609.31596v1, Theorem 5, p. 43). One distilled query of the two-stage protocol (Secs. B 1 and B 2), with the sequential recovery of maximal candidate weight `r_seq` as the index-register recovery channel, admits an exact circuit implementation with `G = O((n² M_{r_seq} + m)L)`, `A = O((n + m)L)` (B58), where `M_{r_seq} = |K_{r_seq}|`. Encoding: one universal constant `C`; the circuit consists of single- and two-qubit gates, computational-basis measurements with classical control, and `2L` raw-oracle queries on `n + m + A` qubits (`A` ancillas in `|0⟩`), and implements the protocol's channel exactly for every raw oracle. The seed state is permutation symmetric (App. B 6), `r_seq ≤ n`, the order is admissible, `n, m, L ≥ 1`, and the aggregator threshold `w*` lies in `[0, L]` (both protocol thresholds, `w* = 1` and `w* = ηL/2`, do).
--
--   Differences from the source:
--   - encoding: O(·) and "exact circuit implementation" with elementary gates, Toffolis O(1), ancillas in |0⟩, mid-circuit measurement with classical control → one universal constant C; a circuit Circ of 1- and 2-qubit unitaries, measurements with classical branching and 2L raw queries on n+m+A qubits; gates counted along the worst branch; implements the protocol channel exactly for every raw oracle Λ; reason: reading R1; Toffoli gates are O(1) elementary gates
--   - reading: one distilled query of the two-stage protocol (Secs. B 1-B 2) with the sequential recovery; permutation-symmetric seed (App. B 6) → twoStageAdv Θ_s L w (seqRec Θ_s ord L) for every perm.-symmetric unit seed, admissible order, r_seq ≤ n, n, m, L ≥ 1 and threshold w* ∈ [0, L]; reason: the protocol's thresholds 1 and ηL/2 lie in [0, L] (the comparator of Sec. B 6 b assumes 0 ≤ ⌈w*⌉ ≤ L); n, m ≥ 1 is the standing assumption; L ≥ 1 query blocks; the seed is permutation symmetric because all seed states of the protocol take the form (21) (Sec. IV C, PDF 11) and the proof prepares |Θ_s⟩ as such (PDF 44); a generic seed would need exponentially many gates
-- source:
--   R. Shen and S. Choi, Oracle Distillation, arXiv:2609.31596v1, Theorem 5, p. 43

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_84.hex_4d.Def_OracleDistill_Entropy
import Definitions.hex_a1.hex_3c.Def_OracleDistill_Oracles
import Definitions.hex_31.hex_26.Def_OracleDistill_Stage2
import Definitions.hex_2e.hex_3e.Def_OracleDistill_Constructions
import Definitions.hex_e3.hex_48.Def_OracleDistill_Circuits

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

namespace OracleDistill

attribute [local instance] Classical.propDecidable

/-- **Theorem 5** (Gate and ancilla complexity of the two-stage protocol; arXiv:2609.31596v1,
Theorem 5, p. 43). One distilled query of the two-stage protocol (Secs. B 1 and B 2), with the
sequential recovery of maximal candidate weight `r_seq` as the index-register recovery channel,
admits an exact circuit implementation with `G = O((n² M_{r_seq} + m)L)`, `A = O((n + m)L)` (B58),
where `M_{r_seq} = |K_{r_seq}|`.
Encoding: one universal constant `C`; the circuit consists of single- and two-qubit gates,
computational-basis measurements with classical control, and `2L` raw-oracle queries on `n + m + A`
qubits (`A` ancillas in `|0⟩`), and implements the protocol's channel exactly for every raw oracle.
The seed state is permutation symmetric (App. B 6), `r_seq ≤ n`, the order is admissible,
`n, m, L ≥ 1`, and the aggregator threshold `w*` lies in `[0, L]` (both protocol thresholds,
`w* = 1` and `w* = ηL/2`, do). -/
theorem theorem_5 :
    ∃ C : ℝ, 0 < C ∧ ∀ (n m L rseq : ℕ), 1 ≤ n → 1 ≤ m → 1 ≤ L → rseq ≤ n →
      ∀ (Θs : Bits n → ℂ), IsUnitVec Θs → PermSymmetric (fun ze : Bits n × Unit => Θs ze.1) →
      ∀ (ord : List (Bits n)), AdmissibleOrder n rseq ord →
      ∀ (w : ℝ), 0 ≤ w → w ≤ L →
        ∃ (A : ℕ) (c : Circ n m (n + m + A)),
          (c.gates : ℝ) ≤ C * (((n : ℝ) ^ 2 * Mr n rseq + m) * L) ∧
          (A : ℝ) ≤ C * (((n : ℝ) + m) * L) ∧ c.queries = 2 * L ∧
          ∀ Λ : Superop (Bits n × Bits m) (Bits n × Bits m),
            c.implements Λ = twoStageAdv Θs L w (seqRec Θs ord L) Λ := by sorry

end OracleDistill

-- Prove2me | Theorems.hex_6b.hex_0d.Thm_OramLB_queue_main
-- name    : OramLB.queue_main
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-11T23:26:03.178537+00:00
-- url     : https://prove2.me/theorems/6b0d5a58-bab8-51da-965b-91b7e146f9d4
-- title:
--   Oblivious queue lower bound
-- statement:
--   **Oblivious queue lower bound, explicit form** (JLN Theorem 2 and §2.2). An oblivious cell-probe queue of `r`-bit elements, with `w`-bit cells, `m` bits of client memory, failure probability at most `1/32` and advantage at most `1/4` against the information-transfer tests, makes in expectation at least `|sqDepths k m r| · 2^k · r / (400 w)` probes on the sequence `push(0̄), pop, …` of `2^k` operations.
-- source:
--   Larsen–Nielsen, CRYPTO 2018, https://eprint.iacr.org/2018/423; Jacob–Larsen–Nielsen, SODA 2019, https://arxiv.org/abs/1810.10635

import Mathlib
import Definitions.hex_05.hex_64.Def_OramLB

namespace OramLB

/-- **Oblivious queue lower bound, explicit form** (JLN Theorem 2 and §2.2).
An oblivious cell-probe queue of `r`-bit elements, with `w`-bit cells, `m` bits of client
memory, failure probability at most `1/32` and advantage at most `1/4` against the
information-transfer tests, makes in expectation at least
`|sqDepths k m r| · 2^k · r / (400 w)` probes on the sequence `push(0̄), pop, …` of
`2^k` operations. -/
theorem queue_main {R Addr Cell State : Type} [Fintype R] [Nonempty R]
    [Fintype Addr] [DecidableEq Addr] [Fintype Cell] [Fintype State] (k m w r : ℕ)
    (hk : 1 ≤ k) (D : DS R (SQOp r) Addr Cell State (Fin (2 ^ r)))
    (hw : 1 ≤ w) (hCell : Fintype.card Cell = 2 ^ w) (hAddr : Fintype.card Addr ≤ 2 ^ w)
    (hState : Fintype.card State ≤ 2 ^ m)
    (hcorr : Correct D (queueProblem r) (2 ^ k) (1 / 32))
    (hsec : ITSecure D k (1 / 4)) :
    ((sqDepths k m r).card : ℝ) * (2 ^ k * r) / (400 * w) ≤
      uexp R (fun ρ => (D.cost ρ (sqHard r (2 ^ k)) : ℝ)) := by
  sorry

end OramLB

-- Prove2me | Theorems.hex_d3.hex_e2.Thm_OramLB_array_main
-- name    : OramLB.array_main
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-11T23:26:01.853247+00:00
-- url     : https://prove2.me/theorems/d3e2f91c-cf45-5629-bb25-d79435db6d61
-- title:
--   Online ORAM lower bound, per-level form
-- statement:
--   **Larsen–Nielsen ORAM lower bound, explicit form** (LN Theorem 2). An oblivious cell-probe data structure for array maintenance on `n = 2^(k-1)` entries of `r` bits (equivalently, an online ORAM), with `w`-bit cells, `m` bits of client memory, failure probability at most `1/32` and advantage at most `1/4` against the information-transfer tests, makes in expectation at least `|arrDepths k m r| · 2^k · r / (400 w)` probes on the sequence `write(0,0̄), read(0), …` of `2^k` operations.
-- source:
--   Larsen–Nielsen, CRYPTO 2018, https://eprint.iacr.org/2018/423; Jacob–Larsen–Nielsen, SODA 2019, https://arxiv.org/abs/1810.10635

import Mathlib
import Definitions.hex_05.hex_64.Def_OramLB

namespace OramLB

/-- **Larsen–Nielsen ORAM lower bound, explicit form** (LN Theorem 2). An oblivious
cell-probe data structure for array maintenance on `n = 2^(k-1)` entries of `r` bits
(equivalently, an online ORAM), with `w`-bit cells, `m` bits of client memory, failure
probability at most `1/32` and advantage at most `1/4` against the information-transfer
tests, makes in expectation at least `|arrDepths k m r| · 2^k · r / (400 w)` probes on the
sequence `write(0,0̄), read(0), …` of `2^k` operations. -/
theorem array_main {R Addr Cell State : Type} [Fintype R] [Nonempty R]
    [Fintype Addr] [DecidableEq Addr] [Fintype Cell] [Fintype State] (k m w r : ℕ)
    (hk : 2 ≤ k) (D : DS R (ArrOp (2 ^ (k - 1)) r) Addr Cell State (Fin (2 ^ r)))
    (hw : 1 ≤ w) (hCell : Fintype.card Cell = 2 ^ w) (hAddr : Fintype.card Addr ≤ 2 ^ w)
    (hState : Fintype.card State ≤ 2 ^ m)
    (hcorr : Correct D (arrayProblem (2 ^ (k - 1)) r) (2 ^ k) (1 / 32))
    (hsec : ITSecure D k (1 / 4)) :
    ((arrDepths k m r).card : ℝ) * (2 ^ k * r) / (400 * w) ≤
      uexp R (fun ρ => (D.cost ρ (arrHard (2 ^ (k - 1)) r (2 ^ k) (Nat.two_pow_pos _)) : ℝ)) := by
  sorry

end OramLB

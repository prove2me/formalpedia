-- Prove2me | Theorems.hex_6f.hex_05.Thm_OramLB_array_log
-- name    : OramLB.array_log
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-11T23:26:02.041962+00:00
-- url     : https://prove2.me/theorems/6f051075-7141-57b5-8d32-345240bdf5d7
-- title:
--   Online ORAM lower bound $\Omega(\log(nr/m))$ with constant $1/400$
-- statement:
--   **Ω(log(nr/m)) bandwidth overhead** (LN Theorem 2, logarithmic form). With `n = 2^(k-1)` entries and `max(16 m, 1024) ≤ n r`, the expected bandwidth overhead `E[#probes] · w / (2^k r)` on the hard sequence is at least `min(k, ⌊log₂ ⌊n r / max(16 m, 1024)⌋⌋ + 1) / 400`.
-- source:
--   Larsen–Nielsen, CRYPTO 2018, https://eprint.iacr.org/2018/423; Jacob–Larsen–Nielsen, SODA 2019, https://arxiv.org/abs/1810.10635

import Mathlib
import Definitions.hex_05.hex_64.Def_OramLB

namespace OramLB

/-- **Ω(log(nr/m)) bandwidth overhead** (LN Theorem 2, logarithmic form). With
`n = 2^(k-1)` entries and `max(16 m, 1024) ≤ n r`, the expected bandwidth overhead
`E[#probes] · w / (2^k r)` on the hard sequence is at least
`min(k, ⌊log₂ ⌊n r / max(16 m, 1024)⌋⌋ + 1) / 400`. -/
theorem array_log {R Addr Cell State : Type} [Fintype R] [Nonempty R]
    [Fintype Addr] [DecidableEq Addr] [Fintype Cell] [Fintype State] (k m w r : ℕ)
    (hk : 2 ≤ k) (D : DS R (ArrOp (2 ^ (k - 1)) r) Addr Cell State (Fin (2 ^ r)))
    (hw : 1 ≤ w) (hCell : Fintype.card Cell = 2 ^ w) (hAddr : Fintype.card Addr ≤ 2 ^ w)
    (hState : Fintype.card State ≤ 2 ^ m)
    (hcorr : Correct D (arrayProblem (2 ^ (k - 1)) r) (2 ^ k) (1 / 32))
    (hsec : ITSecure D k (1 / 4))
    (hmr : max (16 * m) 1024 ≤ 2 ^ (k - 1) * r) :
    ((min k (Nat.log 2 (2 ^ (k - 1) * r / max (16 * m) 1024) + 1) : ℕ) : ℝ) / 400 ≤
      uexp R (fun ρ => (D.cost ρ (arrHard (2 ^ (k - 1)) r (2 ^ k) (Nat.two_pow_pos _)) : ℝ))
        * w / (2 ^ k * r) := by
  sorry

end OramLB

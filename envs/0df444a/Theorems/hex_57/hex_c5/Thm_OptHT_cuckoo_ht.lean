-- Prove2me | Theorems.hex_57.hex_c5.Thm_OptHT_cuckoo_ht
-- name    : OptHT.cuckoo_ht
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-09T21:59:19.365582+00:00
-- url     : https://prove2.me/theorems/57c5eb2b-5ebc-58ba-88f3-2efa18ac5d8d
-- title:
--   Theorem 4.14: oblivious Cuckoo hashing with a stash
-- statement:
--   Let $w,n,s\in\mathbb N$ with $w\ge1$, $n\ge1$ and $32n\le2^w$, and write $L=\lceil\log_2n\rceil$. There is a hash-table machine with $1024$ word registers and a fuel bound such that in every completed run Build makes at most $2^{1100}n(L+1)^2$ memory accesses, each Lookup at most $2^{1100}(s+1)$ and Extract at most $2^{1100}n(L+1)$, and which is
--   $$\frac{4\,(s+1)!}{(32n)^{s+1}}$$
--   -statistically secure (Functionality 4.7, shuffled input, non-recurrent lookups) in the random-oracle model. The error is the Cuckoo stash-overflow bound for $n$ keys, two choices in a table of $\ge16n$ bins, and a stash of size $s$.
-- source:
--   Asharov, Komargodski, Lin, Nayak, Peserico, Shi, OptORAMa: Optimal Oblivious RAM, eprint 2018/892 (Nov 2020 version), https://eprint.iacr.org/2018/892, Theorem 4.14 (cuckooHT), Section 4.5, Appendix C.3

import Mathlib
import Definitions.hex_6e.hex_7f.Def_OblivHT

namespace OptHT

open OblivRAM OblivHT

/-- **Oblivious Cuckoo hashing (Theorem 4.14), explicit constants, exact-assignment variant.**
For `n ≥ 1` elements with `32 n ≤ 2^w` and any stash size `s`, there is a hash-table machine
with `1024` registers in which `Build` costs at most `2^1100 · n · (⌈log₂ n⌉ + 1)²`, each
`Lookup` at most `2^1100 · (s + 1)` (O(1) table cells plus a scan of the stash), `Extract` at
most `2^1100 · n · (⌈log₂ n⌉ + 1)`, and which is `4 (s+1)! / (32 n)^(s+1)`-statistically
secure in the random-oracle model for shuffled inputs and non-recurrent lookups
(the error is the Cuckoo stash-overflow bound `OptBins.cuckoo_stash`). -/
theorem cuckoo_ht (w n s : ℕ) (hw : 1 ≤ w) (hn : 1 ≤ n) (hnw : 32 * n ≤ 2 ^ w) :
    ∃ (M : Machine w 1021) (fuel : ℕ),
      HTCost n M fuel (2 ^ 1100 * n * (Nat.clog 2 n + 1) ^ 2) (2 ^ 1100 * (s + 1))
        (2 ^ 1100 * n * (Nat.clog 2 n + 1)) ∧
      HTSecure n M fuel (4 * ((s + 1).factorial : ℝ) / (32 * (n : ℝ)) ^ (s + 1)) := by
  sorry

end OptHT

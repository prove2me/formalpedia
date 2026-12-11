-- Prove2me | Theorems.hex_81.hex_7a.Thm_OptHT_small_ht
-- name    : OptHT.small_ht
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-09T21:59:25.670747+00:00
-- url     : https://prove2.me/theorems/817acff8-99aa-56d7-ad23-9d923e10e95a
-- title:
--   Theorem 8.6: SmallHT, linear-time hash table for small shuffled inputs
-- statement:
--   Let $w,n,s\in\mathbb N$ with $(\lceil\log_2n\rceil+1)^4\le w$, $n\ge1$ and $32n\le2^w$. There is a hash-table machine with $1024$ word registers and a fuel bound such that in every completed run Build and Extract each make at most $2^{1100}n$ memory accesses and each Lookup at most $2^{1100}(s+1)$, and which is
--   $$\frac{4\,(s+1)!}{(32n)^{s+1}}$$
--   -statistically secure (Functionality 4.7, shuffled input, non-recurrent lookups) in the random-oracle model. In OptORAMa it is applied with $n=\log^9\lambda$ and $s=\log\lambda$.
-- source:
--   Asharov, Komargodski, Lin, Nayak, Peserico, Shi, OptORAMa: Optimal Oblivious RAM, eprint 2018/892 (Nov 2020 version), https://eprint.iacr.org/2018/892, Theorem 8.6, Construction 8.5, Appendix C.4

import Mathlib
import Definitions.hex_6e.hex_7f.Def_OblivHT

namespace OptHT

open OblivRAM OblivHT

/-- **SmallHT (Theorem 8.6), explicit constants.** If the word size is large enough to pack
metadata, `(⌈log₂ n⌉ + 1)^4 ≤ w`, then for `n ≥ 1`, `32 n ≤ 2^w` and any stash size `s` there
is a hash-table machine with `1024` registers whose `Build` and `Extract` cost at most
`2^1100 · n` (linear), each `Lookup` at most `2^1100 · (s + 1)`, and which is
`4 (s+1)! / (32 n)^(s+1)`-statistically secure in the random-oracle model for shuffled
inputs and non-recurrent lookups. (In OptORAMa: `n = log⁹ λ`, `s = log λ`.) -/
theorem small_ht (w n s : ℕ) (hw : (Nat.clog 2 n + 1) ^ 4 ≤ w) (hn : 1 ≤ n)
    (hnw : 32 * n ≤ 2 ^ w) :
    ∃ (M : Machine w 1021) (fuel : ℕ),
      HTCost n M fuel (2 ^ 1100 * n) (2 ^ 1100 * (s + 1)) (2 ^ 1100 * n) ∧
      HTSecure n M fuel (4 * ((s + 1).factorial : ℝ) / (32 * (n : ℝ)) ^ (s + 1)) := by
  sorry

end OptHT

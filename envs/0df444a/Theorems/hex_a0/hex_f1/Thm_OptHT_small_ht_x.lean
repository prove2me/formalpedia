-- Prove2me | Theorems.hex_a0.hex_f1.Thm_OptHT_small_ht_x
-- name    : OptHT.small_ht_x
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-10T17:31:18.775709+00:00
-- url     : https://prove2.me/theorems/a0f106f5-8aee-535a-93de-8ea9359c5acf
-- title:
--   Theorem 8.6 (SmallHT), composable variant: tagged oracle, exported stash, linear space
-- statement:
--   Let $w,n,s\in\mathbb N$ with $(\lceil\log_2n\rceil+1)^4\le w$, $n\ge1$ and $32n\le2^w$. There is a family $(M_{\tau,b})$ of hash-table machines with $963$ word registers and one fuel bound such that for all $\tau<2^w$ and $b+2\le2^w$:
--
--   1. $M_{\tau,b}$ queries the random oracle only at points $x$ with $x_2=\tau$ and $x_1\in\{b,b+1\}$;
--   2. with an exported stash of $m_1=\min(2(s+1),n)$ slots and no second stash, in every completed run Build and Extract each make at most $2^{1090}n$ memory accesses, each Lookup at most $2^{1090}$, and every address is $<2^{1090}n$;
--   3. the table is
--   $$\frac{4\,(s+1)!}{(32n)^{s+1}}$$
--   -statistically secure in the sense of `HTSecureX` (shuffled input, non-recurrent lookups, exported stash).
-- source:
--   Asharov, Komargodski, Lin, Nayak, Peserico, Shi, OptORAMa: Optimal Oblivious RAM, eprint 2018/892 (Nov 2020 version), https://eprint.iacr.org/2018/892, Theorem 8.6, Construction 8.5, Remark 8.10

import Mathlib
import Definitions.hex_fb.hex_11.Def_OblivHT2

namespace OptHT

open OblivRAM OblivHT OblivHT2

/-- **SmallHT (Theorem 8.6), composable variant: instance tags, exported stash, space bound.**
Under the packing hypothesis `(⌈log₂ n⌉ + 1)^4 ≤ w`, for `n ≥ 1`, `32 n ≤ 2^w` and any stash
parameter `s`, there is a family of hash-table machines with `963` registers (`K = 960`, leaving
registers free for a caller), indexed by an instance tag `(τ, b)`, such that the machine for
`(τ, b)` queries the oracle only at points `x` with `x 2 = τ`, `x 1 ∈ {b, b+1}`; `Build`,
`Extract` cost at most `2^1090 · n` (linear), each `Lookup` at most `2^1090` (constant: the
stash is not scanned, it is exported), all addresses are `< 2^1090 · n`, and with an exported
stash of `min (2(s+1)) n` slots (second stash empty) the table is `4 (s+1)! / (32 n)^(s+1)`-secure (same error as
the published `small_ht`). `small_ht` follows by a wrapper that keeps and scans the stash. -/
theorem small_ht_x (w n s : ℕ) (hw : (Nat.clog 2 n + 1) ^ 4 ≤ w) (hn : 1 ≤ n)
    (hnw : 32 * n ≤ 2 ^ w) :
    ∃ (M : ℕ → ℕ → Machine w 960) (fuel : ℕ), ∀ τ b : ℕ, τ < 2 ^ w → b + 2 ≤ 2 ^ w →
      QueriesWithin (M τ b) τ b 2 ∧
      HTCostX n (min (2 * (s + 1)) n) 0 (M τ b) fuel (2 ^ 1090 * n) (2 ^ 1090) (2 ^ 1090 * n)
        (2 ^ 1090 * n) ∧
      HTSecureX n (min (2 * (s + 1)) n) 0 (M τ b) fuel
        (4 * ((s + 1).factorial : ℝ) / (32 * (n : ℝ)) ^ (s + 1)) := by
  sorry

end OptHT

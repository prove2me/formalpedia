-- Prove2me | Theorems.hex_a8.hex_2e.Thm_OptHT_cuckoo_ht_x
-- name    : OptHT.cuckoo_ht_x
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-10T17:31:14.912101+00:00
-- url     : https://prove2.me/theorems/a82e2a7d-387f-5997-be92-5c4ce82171ce
-- title:
--   Oblivious Cuckoo hashing with exported stash (cf. Theorem 4.14), composable variant
-- statement:
--   Let $w,n,s\in\mathbb N$ with $w\ge1$, $n\ge1$ and $32n\le2^w$, and write $L=\lceil\log_2n\rceil$. There is a family $(M_{\tau,b})$ of hash-table machines with $963$ word registers and one fuel bound such that for all $\tau<2^w$ and $b+2\le2^w$:
--
--   1. $M_{\tau,b}$ queries the random oracle only at points $x$ with $x_2=\tau$ and $x_1\in\{b,b+1\}$;
--   2. with an exported stash of $m_1=\min(4(s+1),n)$ slots and no second stash, in every completed run Build and Extract each make at most $2^{1100}n(L+1)$ memory accesses, each Lookup at most $2^{1100}$, and every address is $<2^{1100}n$;
--   3. the table is
--   $$\frac{4\,(s+1)!}{(32n)^{s+1}}$$
--   -statistically secure in the sense of `HTSecureX` (shuffled input, non-recurrent lookups, exported stash).
--
--   The intended construction is two-choice cuckoo hashing into capacity-3 bins with degree peeling, whose active set shrinks on a public schedule; this gives $O(n\log n)$ Build for every $s$.
-- source:
--   Asharov, Komargodski, Lin, Nayak, Peserico, Shi, OptORAMa: Optimal Oblivious RAM, eprint 2018/892 (Nov 2020 version), https://eprint.iacr.org/2018/892, Theorem 4.14 (cuckooHT), Section 4.5, Remark 8.10; construction via two-choice hashing into capacity-3 bins with degree peeling rather than the BFS assignment of Appendix B

import Mathlib
import Definitions.hex_fb.hex_11.Def_OblivHT2

namespace OptHT

open OblivRAM OblivHT OblivHT2

/-- **Oblivious Cuckoo hashing (two-choice cuckoo into capacity-3 bins with degree peeling; cf. Theorem 4.14), composable variant with `O(n log n)` Build.**
For `n ≥ 1`, `32 n ≤ 2^w` and any stash parameter `s`, there is a family of hash-table machines
with `963` registers indexed by an instance tag `(τ, b)` (queries only at `x 2 = τ`,
`x 1 ∈ {b, b+1}`) whose `Build` and `Extract` cost at most `2^1100 · n · (⌈log₂ n⌉ + 1)`
(paper's `O(n log n)`, one log factor below the published `cuckoo_ht` Build), each `Lookup` at
most `2^1100` (stash exported, not scanned), all addresses `< 2^1100 · n` (linear space), and
which, with an exported stash of `min (4(s+1)) n` slots (second stash empty), is `4 (s+1)! / (32 n)^(s+1)`-secure. -/
theorem cuckoo_ht_x (w n s : ℕ) (hw : 1 ≤ w) (hn : 1 ≤ n) (hnw : 32 * n ≤ 2 ^ w) :
    ∃ (M : ℕ → ℕ → Machine w 960) (fuel : ℕ), ∀ τ b : ℕ, τ < 2 ^ w → b + 2 ≤ 2 ^ w →
      QueriesWithin (M τ b) τ b 2 ∧
      HTCostX n (min (4 * (s + 1)) n) 0 (M τ b) fuel (2 ^ 1100 * n * (Nat.clog 2 n + 1))
        (2 ^ 1100) (2 ^ 1100 * n * (Nat.clog 2 n + 1)) (2 ^ 1100 * n) ∧
      HTSecureX n (min (4 * (s + 1)) n) 0 (M τ b) fuel
        (4 * ((s + 1).factorial : ℝ) / (32 * (n : ℝ)) ^ (s + 1)) := by
  sorry

end OptHT

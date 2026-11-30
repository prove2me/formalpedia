-- Prove2me | Theorems.hex_d8.hex_7a.Thm_FrozenGapNativeSpread_native_spread_no_fixed_point
-- name    : FrozenGapNativeSpread.native_spread_no_fixed_point
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-29T03:48:55.541799+00:00
-- url     : https://prove2.me/theorems/d87aa01d-475b-5afa-8d35-2191479f838b
-- title:
--   Equal-clock strict frozen-gap block words with at most 154 type-1 letters per block never close
-- statement:
--   Let $F_1(x)=(2187x+189)/2048$ and $F_2(x)=(59049x+5103)/65536$. Let $U\le154$ and $V$ be such that $3^{7U+10V}<2^{11U+16V}$, and let $b_1,\dots,b_k$ be words over $\{1,2\}$, each with exactly $U$ letters 1 and $V$ letters 2, at least two of them distinct. Then the composite along the concatenation $b_1\cdots b_k$ has no integer fixed point. Proof: all blocks share slope $A=3^{7U+10V}$ and denominator $D=2^{11U+16V}$; every intercept $B$ satisfies $189\mid B$, $5\mid B-4(D-A)$ and $2048\mid 81B-7A$, so intercept differences are multiples of $C=35\cdot2^{11}3^3$; distinct blocks have distinct intercepts. The normalized digits $35(B_{b_i}-B_{b_1})/C$ pass the lap-sum divisibility because the lap sum is coprime to $6$, so the abstract carry-spread bound forces their spread to be at least $D+A$; a one-pass bound on $B$ shows the spread is at most $D-1$ when $U\le154$ (the test holds at $U=154$ and fails at $155$).
-- source:
--   Collatz frozen-gap project (private); rotation/interchange method after K. Knight, Discrete Math. 349 (2026), 114812, and rStation paper 4 v1 (Mahler), Lemma 2 and Corollary 1.

import Mathlib
import Definitions.hex_c9.hex_13.Def_FrozenGapBalancedWords

namespace FrozenGapNativeSpread
open BalancedFrozenGap
theorem native_spread_no_fixed_point (U V : ℕ) (hU : U ≤ 154)
    (hstrict : 3 ^ (7 * U + 10 * V) < 2 ^ (11 * U + 16 * V))
    (bs : List (List Bool)) (hcnt : ∀ x ∈ bs, x.count false = U ∧ x.count true = V)
    (hne : ∃ x ∈ bs, ∃ y ∈ bs, x ≠ y) :
    ¬ ∃ z : ℤ, wordMap bs.flatten (z : ℚ) = z := by sorry
end FrozenGapNativeSpread

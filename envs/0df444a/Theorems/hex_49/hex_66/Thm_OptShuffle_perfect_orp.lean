-- Prove2me | Theorems.hex_49.hex_66.Thm_OptShuffle_perfect_orp
-- name    : OptShuffle.perfect_orp
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-09T21:59:28.571508+00:00
-- url     : https://prove2.me/theorems/496689ad-1ff0-5345-b851-372cf9911a11
-- title:
--   Theorem 4.6: perfectly oblivious random permutation
-- statement:
--   Let $w,s,n$ be natural numbers with $s\ge1$ and $n<2^w$. There is a randomized oblivious circuit $c$ (gates touch at most $8$ cells, draws from sets of size at most $2^w$) of cost at most
--
--   $$2^{1003}\,s\,n\,(\lceil\log_2 n\rceil+1)$$
--
--   such that for all arrays $x,y$ of $n$ records
--
--   $$\Pr_t[\mathrm{out}_c(t,x)=y]=\Pr_{\pi\in S_n}[x\circ\pi=y].$$
--
--   The circuit permutes every input uniformly at random, never fails, and has a fixed access pattern, hence is a perfectly oblivious random permutation in $O(n\log n)$ time.
--
--   **Formalization Note** $\lceil\log_2 n\rceil$ is `Nat.clog 2 n`, equal to $0$ for $n\le1$.
-- source:
--   Asharov, Komargodski, Lin, Nayak, Peserico, Shi, OptORAMa: Optimal Oblivious RAM, https://eprint.iacr.org/2018/892 (Nov 2020 version), Theorem 4.6, Algorithm 6.8 (Section 6.4)

import Mathlib
import Definitions.hex_42.hex_01.Def_OptShuffle

namespace OptShuffle

open OblivCircuit

/-- **Theorem 4.6 (perfectly oblivious random permutation), explicit.** For all word sizes `w`,
record sizes `s ≥ 1` and lengths `n < 2^w`, there is a randomized oblivious circuit (gates touch
at most `8` cells, random draws from sets of size `≤ 2^w`) of cost at most
`2^1003 · s · n · (⌈log₂ n⌉ + 1)` whose output on every input `x` is distributed exactly as
`x ∘ π` for a uniform permutation `π`. Its access pattern is fixed, so it is perfectly
oblivious, and it never fails. -/
theorem perfect_orp (w s n : ℕ) (hs : 0 < s) (hn : n < 2 ^ w) :
    ∃ c : Circuit (Word w), c.MaxArity 8 ∧ c.MaxSample (2 ^ w) ∧
      c.cost ≤ 2 ^ 1003 * s * n * (Nat.clog 2 n + 1) ∧
      ∀ (x y : Fin n → Rec w s),
        c.prob (fun t => output c t x = y) =
          uprob (fun π : Equiv.Perm (Fin n) => x ∘ π = y) := by sorry

end OptShuffle

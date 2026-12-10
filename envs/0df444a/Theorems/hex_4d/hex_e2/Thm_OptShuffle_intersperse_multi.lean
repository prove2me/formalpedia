-- Prove2me | Theorems.hex_4d.hex_e2.Thm_OptShuffle_intersperse_multi
-- name    : OptShuffle.intersperse_multi
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-09T21:59:22.60731+00:00
-- url     : https://prove2.me/theorems/4de2156d-621d-59ba-b3c8-d7b6f76a5457
-- title:
--   Claim 6.5 (Intersperse$^{(k)}$): merging $k$ shuffled arrays
-- statement:
--   Let $w,s,k$ be natural numbers and $n_0,\dots,n_{k-1}$ block lengths with $s\ge1$ and $N=\sum_i n_i<2^w$. There is a randomized oblivious circuit $c$ (gates touch at most $8$ cells, draws from sets of size at most $2^w$) of cost at most
--
--   $$2^{1003}\, s\sum_{i=0}^{k-1}(k-i)\,n_i$$
--
--   such that for all arrays $x,y$ of $N$ records
--
--   $$\Pr_{(\pi_i)_{i<k},\,t}\big[\mathrm{out}_c(t,\,x\circ(\pi_0\oplus\cdots\oplus\pi_{k-1}))=y\big]=\Pr_{\pi\in S_N}[x\circ\pi=y],$$
--
--   with $\pi_i\in S_{n_i}$ and the tape independent and uniform.
--
--   The weights $k-i$ (0-indexed; $k-i+1$ in the paper's 1-indexed notation) reflect that block $i$ takes part in $k-i$ successive merges; for geometrically growing blocks the cost is linear, as needed in the ORAM rebuild.
-- source:
--   Asharov, Komargodski, Lin, Nayak, Peserico, Shi, OptORAMa: Optimal Oblivious RAM, https://eprint.iacr.org/2018/892 (Nov 2020 version), Claim 6.5, Algorithm 6.4, proof in Appendix C.2

import Mathlib
import Definitions.hex_42.hex_01.Def_OptShuffle

namespace OptShuffle

open OblivCircuit

/-- **Claim 6.5 (Intersperse of `k` arrays), explicit.** For all word sizes `w`, record sizes
`s ≥ 1` and block lengths `ns 0, …, ns (k-1)` with total `n = ∑ ns i < 2^w`, there is a
randomized oblivious circuit (gates touch at most `8` cells, random draws from sets of size
`≤ 2^w`) of cost at most `2^1003 · s · ∑ᵢ (k - i) · ns i` such that, if each block of the input is
shuffled by an independent uniform permutation, the output is distributed exactly as a uniform
permutation of the whole input. (The weights `k - i` make the cost `O(n)` for geometrically
growing blocks, as in the ORAM rebuild.) -/
theorem intersperse_multi (w s k : ℕ) (ns : Fin k → ℕ) (hs : 0 < s) (hn : ∑ i, ns i < 2 ^ w) :
    ∃ c : Circuit (Word w), c.MaxArity 8 ∧ c.MaxSample (2 ^ w) ∧
      c.cost ≤ 2 ^ 1003 * s * ∑ i : Fin k, (k - (i : ℕ)) * ns i ∧
      ∀ (x y : Fin (∑ i, ns i) → Rec w s),
        uprob (fun ω : ((i : Fin k) → Equiv.Perm (Fin (ns i))) × c.Tape =>
            output c ω.2 (x ∘ multiBlockPerm ns ω.1) = y) =
          uprob (fun π : Equiv.Perm (Fin (∑ i, ns i)) => x ∘ π = y) := by sorry

end OptShuffle

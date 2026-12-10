-- Prove2me | Theorems.hex_5f.hex_26.Thm_OptShuffle_intersperse
-- name    : OptShuffle.intersperse
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-09T21:59:21.827758+00:00
-- url     : https://prove2.me/theorems/5f26be4b-644b-5349-a1eb-da82dbe3cd50
-- title:
--   Claim 6.3 (Intersperse): merging two shuffled arrays
-- statement:
--   Let $w,s,n_0,n_1$ be natural numbers with $s\ge1$ and $n=n_0+n_1<2^w$. There is a randomized oblivious circuit $c$ over $w$-bit words in which every gate touches at most $8$ cells and draws from a set of size at most $2^w$, with cost at most $2^{1002}\,s\,(n_0+n_1)$, such that for all arrays $x,y$ of $n$ records of $s$ words
--
--   $$\Pr_{\pi_0\in S_{n_0},\,\pi_1\in S_{n_1},\,t}\big[\mathrm{out}_c(t,\,x\circ(\pi_0\oplus\pi_1))=y\big]=\Pr_{\pi\in S_n}[x\circ\pi=y],$$
--
--   where $\pi_0,\pi_1$ and the tape $t$ are independent and uniform.
--
--   If the two parts of the input are independently and uniformly shuffled, the output of Intersperse is a uniformly shuffled copy of the whole array: the circuit implements $F_{\mathrm{Shuffle}}$ in linear time. Since the access pattern is fixed, it is perfectly oblivious.
-- source:
--   Asharov, Komargodski, Lin, Nayak, Peserico, Shi, OptORAMa: Optimal Oblivious RAM, https://eprint.iacr.org/2018/892 (Nov 2020 version), Claim 6.3, Algorithm 6.1, proof in Appendix C.2

import Mathlib
import Definitions.hex_42.hex_01.Def_OptShuffle

namespace OptShuffle

open OblivCircuit

/-- **Claim 6.3 (Intersperse), explicit.** For all word sizes `w`, record sizes `s ≥ 1` and
lengths `n₀, n₁` with `n₀ + n₁ < 2^w`, there is a randomized oblivious circuit (gates touch at
most `8` cells and draw at most one uniform value from a set of size `≤ 2^w`) of cost at most
`2^1002 · s · (n₀ + n₁)` with the following property. If its input is `x ∘ blockPerm π₀ π₁`, the
two parts of `x` shuffled by independent uniform permutations `π₀, π₁`, then its output is
distributed exactly as `x ∘ π` for a uniform permutation `π` of all `n₀ + n₁` positions. -/
theorem intersperse (w s n₀ n₁ : ℕ) (hs : 0 < s) (hn : n₀ + n₁ < 2 ^ w) :
    ∃ c : Circuit (Word w), c.MaxArity 8 ∧ c.MaxSample (2 ^ w) ∧
      c.cost ≤ 2 ^ 1002 * s * (n₀ + n₁) ∧
      ∀ (x y : Fin (n₀ + n₁) → Rec w s),
        uprob (fun ω : Equiv.Perm (Fin n₀) × Equiv.Perm (Fin n₁) × c.Tape =>
            output c ω.2.2 (x ∘ blockPerm ω.1 ω.2.1) = y) =
          uprob (fun π : Equiv.Perm (Fin (n₀ + n₁)) => x ∘ π = y) := by sorry

end OptShuffle

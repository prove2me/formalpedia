-- Prove2me | Theorems.hex_c2.hex_7b.Thm_OptShuffle_intersperse_rd
-- name    : OptShuffle.intersperse_rd
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-09T21:59:21.74091+00:00
-- url     : https://prove2.me/theorems/c27b734b-4433-5e24-9db2-aa3b7d2f7b81
-- title:
--   Claim 6.7 (IntersperseRD): interspersing reals and dummies
-- statement:
--   Let $w,s,n$ be natural numbers with $s\ge1$, $n<2^w$, and let $\mathrm{mark}$ assign to every header word a bit (true = real, false = dummy). There is a randomized oblivious circuit $c$ (gates touch at most $8$ cells, draws from sets of size at most $2^w$) of cost at most $2^{1002}\,s\,n$ such that for every record $d$ and all arrays $x,y$ of $n$ records: if every dummy record of $x$ equals $d$, then
--
--   $$\Pr_{\pi\in F_x,\,t}\big[\mathrm{out}_c(t,\,x\circ\pi)=y\big]=\Pr_{\pi\in S_n}[x\circ\pi=y],\qquad F_x=\{\pi\in S_n:\pi(i)=i\text{ for every dummy position }i\},$$
--
--   with $\pi$ uniform on $F_x$ and independent of the tape.
--
--   The real records are in random order among the real positions, the dummies are at arbitrary (adversary-known) positions; the output is a uniformly shuffled copy of the array. The circuit depends on $n$ and the mark function only, not on the number of reals.
-- source:
--   Asharov, Komargodski, Lin, Nayak, Peserico, Shi, OptORAMa: Optimal Oblivious RAM, https://eprint.iacr.org/2018/892 (Nov 2020 version), Claim 6.7, Algorithm 6.6, proof in Appendix C.2

import Mathlib
import Definitions.hex_42.hex_01.Def_OptShuffle

namespace OptShuffle

open OblivCircuit OptCompact

/-- **Claim 6.7 (IntersperseRD: interspersing reals and dummies), explicit.** For all word sizes
`w`, record sizes `s ≥ 1`, lengths `n < 2^w` and real/dummy marks (a function of the header word,
`true` = real), there is a randomized oblivious circuit (gates touch at most `8` cells, random
draws from sets of size `≤ 2^w`) of cost at most `2^1002 · s · n` such that: for every array `x`
whose dummy records all equal one record `dum`, if the real records are shuffled among the real
positions by a uniform permutation (dummies stay in place, at positions possibly known to the
adversary), the output is distributed exactly as a uniform permutation of `x`. -/
theorem intersperse_rd (w s n : ℕ) (hs : 0 < s) (mark : Word w → Bool) (hn : n < 2 ^ w) :
    ∃ c : Circuit (Word w), c.MaxArity 8 ∧ c.MaxSample (2 ^ w) ∧ c.cost ≤ 2 ^ 1002 * s * n ∧
      ∀ (dum : Rec w s) (x y : Fin n → Rec w s),
        (∀ i, mark (header hs (x i)) = false → x i = dum) →
        uprob (fun ω : {π : Equiv.Perm (Fin n) //
              ∀ i, mark (header hs (x i)) = false → π i = i} × c.Tape =>
            output c ω.2 (x ∘ ω.1.1) = y) =
          uprob (fun π : Equiv.Perm (Fin n) => x ∘ π = y) := by sorry

end OptShuffle

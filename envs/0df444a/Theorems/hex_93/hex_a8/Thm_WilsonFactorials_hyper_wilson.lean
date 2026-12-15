-- Prove2me | Theorems.hex_93.hex_a8.Thm_WilsonFactorials_hyper_wilson
-- name    : WilsonFactorials.hyper_wilson
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:11:39.479534+00:00
-- url     : https://prove2.me/theorems/93a859c3-02b9-5381-b3fe-a9ed479c640a
-- title:
--   Wilson's theorem for hyperfactorials
-- statement:
--   For every odd prime $p$, $H(p-1) \equiv (-1)^{(p-1)/2}\, (p-1)!! \pmod p$, where $H(n) = \prod_{k=1}^{n} k^k$. So the sign is $+$ for $p \equiv 1 \pmod 4$ and $-$ for $p \equiv 3 \pmod 4$.
--
--   _Role:_ Theorem 5 of Aebi–Cairns.
--
--   Source: C. Aebi and G. Cairns, *Generalizations of Wilson's theorem for double-, hyper-, sub- and superfactorials*, arXiv:1302.3676. Lean proof by Rasmus Østergaard, with assistance from ChatGPT.
-- source:
--   C. Aebi and G. Cairns, Generalizations of Wilson's theorem for double-, hyper-, sub- and superfactorials, https://arxiv.org/abs/1302.3676, Theorem 5

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.NumberTheory.Wilson
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Data.Nat.Factorial.SuperFactorial
import Definitions.hex_fd.hex_26.Def_WilsonFactorials

open Nat Finset

theorem WilsonFactorials.hyper_wilson (p : ℕ) (hp : p.Prime) (ho : Odd p) :
    (WilsonFactorials.hyperFactorial (p - 1) : ZMod p) =
      (-1 : ZMod p) ^ ((p - 1) / 2) * (doubleFactorial (p - 1) : ZMod p) := by sorry

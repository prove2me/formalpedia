-- Prove2me | Theorems.hex_9a.hex_4a.Thm_WilsonFactorials_reflection
-- name    : WilsonFactorials.reflection
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:11:38.494653+00:00
-- url     : https://prove2.me/theorems/9a4a68ad-4026-55a9-aa19-1178b4b1d71c
-- title:
--   Complementary factorials mod p
-- statement:
--   Let $p$ be prime and $a + b + 1 = p$. Then $a!\, b! \equiv (-1)^{a+1} \pmod p$ (in $\mathbb{Z}/p$).
--
--   _Role:_ the key lemma behind `super_wilson` and `hyper_wilson`; for $a = 0$ it is Wilson's theorem.
--
--   Source: C. Aebi and G. Cairns, *Generalizations of Wilson's theorem for double-, hyper-, sub- and superfactorials*, arXiv:1302.3676. Lean proof by Rasmus Østergaard, with assistance from ChatGPT.
-- source:
--   C. Aebi and G. Cairns, Generalizations of Wilson's theorem for double-, hyper-, sub- and superfactorials, https://arxiv.org/abs/1302.3676, auxiliary lemma for Theorems 2 and 5

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.NumberTheory.Wilson
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Data.Nat.Factorial.SuperFactorial
import Definitions.hex_fd.hex_26.Def_WilsonFactorials

open Nat Finset

theorem WilsonFactorials.reflection {p : ℕ} [Fact p.Prime] (a b : ℕ) (h : a + b + 1 = p) :
    (a ! : ZMod p) * (b ! : ZMod p) = (-1 : ZMod p) ^ (a + 1) := by sorry

-- Prove2me | Theorems.hex_4f.hex_f8.Thm_WilsonFactorials_super_wilson
-- name    : WilsonFactorials.super_wilson
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:11:38.427817+00:00
-- url     : https://prove2.me/theorems/4ff8332b-e4ee-5be2-b112-81bdc78bc512
-- title:
--   Wilson's theorem for superfactorials
-- statement:
--   For every prime $p$, $\mathrm{sf}(p-1) \equiv (p-1)!! \pmod p$, where $\mathrm{sf}(n) = \prod_{k=1}^{n} k!$ is the superfactorial.
--
--   _Role:_ Theorem 2 of Aebi–Cairns.
--
--   Source: C. Aebi and G. Cairns, *Generalizations of Wilson's theorem for double-, hyper-, sub- and superfactorials*, arXiv:1302.3676. Lean proof by Rasmus Østergaard, with assistance from ChatGPT.
-- source:
--   C. Aebi and G. Cairns, Generalizations of Wilson's theorem for double-, hyper-, sub- and superfactorials, https://arxiv.org/abs/1302.3676, Theorem 2

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.NumberTheory.Wilson
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Data.Nat.Factorial.SuperFactorial
import Definitions.hex_fd.hex_26.Def_WilsonFactorials

open Nat Finset

theorem WilsonFactorials.super_wilson (p : ℕ) (hp : p.Prime) :
    superFactorial (p - 1) ≡ doubleFactorial (p - 1) [MOD p] := by sorry

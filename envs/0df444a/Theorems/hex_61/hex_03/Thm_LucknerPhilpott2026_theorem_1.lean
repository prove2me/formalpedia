-- Prove2me | Theorems.hex_61.hex_03.Thm_LucknerPhilpott2026_theorem_1
-- name    : LucknerPhilpott2026.theorem_1
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-01T14:03:16.382368+00:00
-- url     : https://prove2.me/theorems/610316c2-9f28-56b4-9acf-3effb99f6358
-- title:
--   Luckner and Philpott Theorem 1: infinitely many translated unit sensitive primes (shifts in [0, ∞))
-- statement:
--   Let $A=124703827160493827160493827160493827160493827160493827035790$ and $B=41459060189171787548442999328384678040412832671445258454633$. There are infinitely many primes $p=Am+B$ ($m\ge0$) that are $[0,\infty)$-translated unit sensitive.
--
--   Here a positive integer $n$ is **$[0,\infty)$-translated unit sensitive** if for every $d\ge0$ and every digit $c\in\{0,\dots,9\}$ the number $n\cdot10^d-(n\cdot10^d\bmod 10)+c$ (append $d$ zeros, then set the unit digit to $c$) is composite unless it equals $n$.
--
--   This is Theorem 1 of Luckner and Philpott (2026).
-- source:
--   T. Luckner, R. J. Philpott, d-Translated Unit Sensitive Primes, arXiv:2607.25910v1 (28 Jul 2026), https://arxiv.org/abs/2607.25910 p. 6, Theorem 1.

import Definitions.hex_26.hex_85.Def_LucknerPhilpott2026_Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.NumberTheory.PrimeCounting

open LucknerPhilpott2026

namespace LucknerPhilpott2026
theorem theorem_1 :
    {p : ℕ | p.Prime ∧ (∃ m : ℕ, p = 124703827160493827160493827160493827160493827160493827035790 * m +
        41459060189171787548442999328384678040412832671445258454633) ∧
      ∀ d : ℕ, IsTranslatedUnitSensitive d p}.Infinite := by sorry
end LucknerPhilpott2026

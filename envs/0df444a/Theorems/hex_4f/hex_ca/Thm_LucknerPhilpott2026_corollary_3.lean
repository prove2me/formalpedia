-- Prove2me | Theorems.hex_4f.hex_ca.Thm_LucknerPhilpott2026_corollary_3
-- name    : LucknerPhilpott2026.corollary_3
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-01T14:03:54.515616+00:00
-- url     : https://prove2.me/theorems/4fca488d-adc0-5856-a0bd-02b53262f7ff
-- title:
--   Luckner and Philpott Corollary 3: infinitely many prime Brier numbers in a progression
-- statement:
--   For the explicit $A$ and $B$ of Corollary 3 there are infinitely many primes $p=Am+B$ ($m\ge0$) that are Brier numbers.
--
--   An odd $k$ is a **Brier number** if $k\cdot2^n+1$ and $k\cdot2^n-1$ are composite for every $n\ge0$.
--
--   This is Corollary 3 of Luckner and Philpott (2026).
-- source:
--   T. Luckner, R. J. Philpott, d-Translated Unit Sensitive Primes, arXiv:2607.25910v1 (28 Jul 2026), https://arxiv.org/abs/2607.25910 p. 7, Corollary 3.

import Definitions.hex_26.hex_85.Def_LucknerPhilpott2026_Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.NumberTheory.PrimeCounting

open LucknerPhilpott2026

namespace LucknerPhilpott2026
theorem corollary_3 :
    {p : ℕ | p.Prime ∧ (∃ m : ℕ, p = 19613577555635811210751525911492599150619172808998516420233576073634048313995204010 * m +
        7609973832199104332900520118697392466473343921195005927808542086911702037440072483) ∧ IsBrier p}.Infinite := by sorry
end LucknerPhilpott2026

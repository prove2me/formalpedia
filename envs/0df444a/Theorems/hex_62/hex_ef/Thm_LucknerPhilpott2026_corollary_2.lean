-- Prove2me | Theorems.hex_62.hex_ef.Thm_LucknerPhilpott2026_corollary_2
-- name    : LucknerPhilpott2026.corollary_2
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-01T14:03:47.23759+00:00
-- url     : https://prove2.me/theorems/62ef5ff0-77a5-582c-bd65-76ebc1cce4c3
-- title:
--   Luckner and Philpott Corollary 2: infinitely many prime Riesel numbers in a progression
-- statement:
--   For the explicit $A$ and $B$ of Corollary 2 there are infinitely many primes $p=Am+B$ ($m\ge0$) that are Riesel numbers, i.e. odd with $p\cdot2^n-1$ composite for every $n\ge0$.
--
--   This is Corollary 2 of Luckner and Philpott (2026).
-- source:
--   T. Luckner, R. J. Philpott, d-Translated Unit Sensitive Primes, arXiv:2607.25910v1 (28 Jul 2026), https://arxiv.org/abs/2607.25910 p. 6, Corollary 2.

import Definitions.hex_26.hex_85.Def_LucknerPhilpott2026_Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.NumberTheory.PrimeCounting

open LucknerPhilpott2026

namespace LucknerPhilpott2026
theorem corollary_2 :
    {p : ℕ | p.Prime ∧ (∃ m : ℕ, p = 3189762509404991434026267111935081578564848099075598418737381122 * m +
        1464481329052452484012410951111069258728979724777952402192519099) ∧ IsRiesel p}.Infinite := by sorry
end LucknerPhilpott2026

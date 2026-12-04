-- Prove2me | Theorems.hex_8f.hex_f2.Thm_LucknerPhilpott2026_B_prime
-- name    : LucknerPhilpott2026.B_prime
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-01T14:03:24.245275+00:00
-- url     : https://prove2.me/theorems/8ff2a013-3c33-5043-a537-8904e9c703d2
-- title:
--   The prime B of Theorem 1 is translated unit sensitive (shifts in [0, ∞))
-- statement:
--   The number $B=41459060189171787548442999328384678040412832671445258454633$ is prime, and it is $d$-translated unit sensitive for every $d\ge0$.
--
--   Here a positive integer $n$ is **$[0,\infty)$-translated unit sensitive** if for every $d\ge0$ and every digit $c\in\{0,\dots,9\}$ the number $n\cdot10^d-(n\cdot10^d\bmod 10)+c$ (append $d$ zeros, then set the unit digit to $c$) is composite unless it equals $n$.
--
--   The paper states this after Theorem 1, calling $B$ the first known example; only the mathematical property is formalized here.
-- source:
--   T. Luckner, R. J. Philpott, d-Translated Unit Sensitive Primes, arXiv:2607.25910v1 (28 Jul 2026), https://arxiv.org/abs/2607.25910 p. 6, remark after Theorem 1 ('Since B is prime, B is the first known example ...').

import Definitions.hex_26.hex_85.Def_LucknerPhilpott2026_Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.NumberTheory.PrimeCounting

open LucknerPhilpott2026

namespace LucknerPhilpott2026
theorem B_prime :
    Nat.Prime 41459060189171787548442999328384678040412832671445258454633 ∧
      ∀ d : ℕ, IsTranslatedUnitSensitive d 41459060189171787548442999328384678040412832671445258454633 := by sorry
end LucknerPhilpott2026

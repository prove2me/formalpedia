-- Prove2me | Theorems.hex_cb.hex_41.Thm_LucknerPhilpott2026_corollary_4
-- name    : LucknerPhilpott2026.corollary_4
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-01T14:04:11.178167+00:00
-- url     : https://prove2.me/theorems/cb41a69e-43b2-5bbc-8887-641f8cdc8f97
-- title:
--   Luckner and Philpott Corollary 4: k consecutive translated unit sensitive Brier primes
-- statement:
--   For every integer $k\ge1$ there is an index $\ell$ such that the $k$ consecutive primes $p_\ell,p_{\ell+1},\dots,p_{\ell+k-1}$ are each $[0,\infty)$-translated unit sensitive and Brier numbers. Here $p_0=2,p_1=3,\dots$ is the increasing enumeration of the primes.
--
--   Here a positive integer $n$ is **$[0,\infty)$-translated unit sensitive** if for every $d\ge0$ and every digit $c\in\{0,\dots,9\}$ the number $n\cdot10^d-(n\cdot10^d\bmod 10)+c$ (append $d$ zeros, then set the unit digit to $c$) is composite unless it equals $n$.
--
--   An odd $k$ is a **Brier number** if $k\cdot2^n+1$ and $k\cdot2^n-1$ are composite for every $n\ge0$.
--
--   This is Corollary 4 of Luckner and Philpott (2026), derived there from Shiu's theorem.
--
--   **Formalization Note** $p_i$ is `Nat.nth Nat.Prime i`, indexed from $0$.
-- source:
--   T. Luckner, R. J. Philpott, d-Translated Unit Sensitive Primes, arXiv:2607.25910v1 (28 Jul 2026), https://arxiv.org/abs/2607.25910 p. 7, Corollary 4 (Shiu corollary); Corollary 5 (Maynard corollary) has the same conclusion.

import Definitions.hex_26.hex_85.Def_LucknerPhilpott2026_Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.NumberTheory.PrimeCounting

open LucknerPhilpott2026

namespace LucknerPhilpott2026
theorem corollary_4 (k : ℕ) (hk : 0 < k) :
    ∃ l : ℕ, ∀ i : ℕ, i < k →
      (∀ d : ℕ, IsTranslatedUnitSensitive d (Nat.nth Nat.Prime (l + i))) ∧
        IsBrier (Nat.nth Nat.Prime (l + i)) := by sorry
end LucknerPhilpott2026

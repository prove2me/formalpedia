-- Prove2me | Theorems.hex_62.hex_09.Thm_LL_IwaniecSqfree1122_iwaniec_squarefree_saving1122
-- name    : LL_IwaniecSqfree1122.iwaniec_squarefree_saving1122
-- status  : Proved
-- author  : @sthubbar
-- created : 2026-11-27T12:15:33.229475+00:00
-- url     : https://prove2.me/theorems/62098a21-5989-59cc-b3bc-7462b6b613ee
-- title:
--   Squarefree saving $\sum|\mu(n)|n^{-\sigma}\le(1-4^{-\sigma})\zeta(\sigma)$
-- statement:
--   For every real $\sigma>1$, $\sum_{n\ge1}|\mu(n)|\,n^{-\sigma}\le(1-4^{-\sigma})\sum_{n\ge1}n^{-\sigma}$, where the left side is written as $\sum_{n\ge0}$ of the absolute values of the $L$-series terms of $\mu$ at $\sigma$, and the right sum includes $n=0$ with term $1/0^{\sigma}=0$.
-- source:
--   H. Iwaniec, On zeros of Dirichlet's L series, Invent. Math. 23 (1974), page 103, the line before display (16).

import Mathlib

open Finset Real

namespace LL_IwaniecSqfree1122
theorem iwaniec_squarefree_saving1122 (σ : ℝ) (hσ : 1 < σ) :
    ∑' n : ℕ, ‖LSeries.term (fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℂ))
      (σ : ℂ) n‖ ≤ (1 - (4 : ℝ) ^ (-σ)) * ∑' n : ℕ, 1 / (n : ℝ) ^ σ := by sorry
end LL_IwaniecSqfree1122

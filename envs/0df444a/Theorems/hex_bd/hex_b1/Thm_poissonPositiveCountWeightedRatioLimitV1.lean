-- Prove2me | Theorems.hex_bd.hex_b1.Thm_poissonPositiveCountWeightedRatioLimitV1
-- name    : poissonPositiveCountWeightedRatioLimitV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T13:08:36.188064+00:00
-- url     : https://prove2.me/theorems/bdb15ad5-c613-5ea4-9b77-2caf467ad8ea
-- title:
--   Poisson weighted positive-count tail-ratio limit
-- statement:
--   If the nth positive-count ratio tends to n and all ratios obey a common exponential envelope, their Poisson-weighted sum converges to the Poisson rate.
-- source:
--   Kyprianou Chapter 7, Lemma 7.15, marked regeneration

import Mathlib
open Filter
open scoped Topology
set_option autoImplicit false

theorem poissonPositiveCountWeightedRatioLimitV1
    (lam B C : Real) (hLam : 0 ≤ lam) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (f : Real → Nat → Real)
    (hLimits : ∀ n : Nat, Tendsto (fun x => f x n) atTop (nhds ((n : Real)+1)))
    (hDom : ∀ᶠ x : Real in atTop, ∀ n : Nat, |f x n| ≤ C * B^(n+1)) :
    Tendsto (fun x : Real =>
      Real.exp (-lam) * ∑' n : Nat, (lam^(n+1) / ((n+1).factorial : Real)) * f x n)
      atTop (nhds lam) := by sorry

-- Prove2me | Theorems.hex_57.hex_49.Thm_NUS_miss_bound
-- name    : NUS.miss_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:00:54.980574+00:00
-- url     : https://prove2.me/theorems/5749ac9a-95ac-4865-a353-b0b0f9f76d75
-- title:
--   NUS: miss bound
-- statement:
--   **The single-family miss bound.**  Let `R` be a family of configurations retained for
--   the partition `σ` (distinguished elements on the `true` side, multisets on the `false`
--   side), with pairwise distinct distinguished elements and multisets and `|R| ≥ ρ > 0`.
--   Under the Bernoulli(θ) random set `T = {v | ω v = true}` the probability that no
--   configuration of `R` is hit is at most `8/μ₀ + exp (-θ μ₀/2)`, where
--   `μ₀ = min (√(ρ/2)/2) (θρ/4)` is a lower bound on the expected number of covered
--   off-side vertices.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L840-L1222
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L840-L1222

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
set_option autoImplicit false
open NUS
universe u
open Bernoulli
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem NUS.miss_bound (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (R : Finset (Configuration V)) (σ : V → Bool)
    (hret : ∀ c ∈ R, σ c.j = true ∧ ∀ v ∈ c.τ, σ v = false)
    (hj : Set.InjOn Configuration.j (R : Set (Configuration V)))
    (hτ : Set.InjOn Configuration.τ (R : Set (Configuration V)))
    {ρ : ℝ} (hρ : 0 < ρ) (hRcard : ρ ≤ (R.card : ℝ)) :
    expect θ (fun ω : V → Bool =>
        if ∃ c ∈ R, ω c.j = true ∧ ∃ v ∈ c.τ, ω v = true then (0 : ℝ) else 1)
      ≤ 8 / min (Real.sqrt (ρ / 2) / 2) (θ * ρ / 4)
        + Real.exp (-(θ * min (Real.sqrt (ρ / 2) / 2) (θ * ρ / 4) / 2)) := by sorry

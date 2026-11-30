-- Prove2me | Theorems.hex_69.hex_18.Thm_GRH_prime_prefix_average_recovers_corrected_ramp_at_quasipolynomial_cutoff
-- name    : GRH.prime_prefix_average_recovers_corrected_ramp_at_quasipolynomial_cutoff
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T04:25:07.023257+00:00
-- url     : https://prove2.me/theorems/6918292a-7c34-421c-84d8-4ade83e59680
-- title:
--   Truncating a signed prime-counting average at a quasipolynomial height
-- statement:
--   For every fixed nonprincipal character the negative corrected prime ramp is approximated by k times the weighted sum of ordinary signed prime prefixes A(n)/(n(n+1)) from k to M-1. The error is at most E k exp(-a sqrt(log M)) uniformly for all M at least k and all sufficiently large k. The explicit cutoff k^((1+floor(log2 k))^2) gives error at most E/k.
-- source:
--   Finite signed prime input https://prove2.me/theorems/d173562c-76bd-5715-a132-9b0e0fa0b112 and the corrected prime ramp https://prove2.me/theorems/ba6d43a5-a1ac-42c8-9d2e-bf1831d487db.

import Mathlib
open Finset Filter ArithmeticFunction
open scoped Topology

theorem GRH.prime_prefix_average_recovers_corrected_ramp_at_quasipolynomial_cutoff (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    let f := fun n : ℕ => (if n.Prime then Real.log n else 0)*(χ (n:ZMod q)).re
    let A := fun n : ℕ => ∑ i ∈ range (n+1), f i
    let V := fun k M : ℕ => (k:ℝ)*∑ n ∈ Ico k M, A n/((n:ℝ)*((n:ℝ)+1))
    let d := (deriv χ.LFunction 1 / χ.LFunction 1).re +
      ∑' n : ℕ, (if n.Prime then 0 else vonMangoldt n)*(χ (n:ZMod q)).re/n
    let P := fun k : ℕ => (∑ n ∈ range (k+1) with n.Prime,
      Real.log n*(χ (n:ZMod q)).re*max ((k:ℝ)/n-1) 0)+(k:ℝ)*d
    ∃ a E : ℝ, 0<a ∧ 0≤E ∧
      (∀ᶠ k : ℕ in atTop, ∀ M : ℕ, k ≤ M → |P k+V k M| ≤
        E*(k:ℝ)*Real.exp (-a*Real.sqrt (Real.log M))) ∧
      (∀ᶠ k : ℕ in atTop, let M := k^((Nat.log 2 k+1)^2); |P k+V k M| ≤ E/(k:ℝ)) := by sorry

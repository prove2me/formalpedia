-- Prove2me | Theorems.hex_52.hex_3f.Thm_hypergeometric_count_variation_is_uniform_under_vanishing_sampling_fraction
-- name    : hypergeometric_count_variation_is_uniform_under_vanishing_sampling_fraction
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T05:40:19.503738+00:00
-- url     : https://prove2.me/theorems/523f47d4-03a2-5f99-8b97-dc3f99f765c7
-- title:
--   Uniform total-variation bound for marked-item counts
-- statement:
--   From N>0 items with K marked, draw r≤N items uniformly without replacement or independently with replacement. The total variation between the laws of the two success counts is at most r/(N−r+1). In particular it vanishes uniformly over K as r/N tends to zero, including K=0 and K=N.
-- source:
--   Formalized research result, inventory entry P02-04.

import Definitions.hex_e9.hex_d8.Def_B66P0204
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open scoped BigOperators
open MarkedSampling

theorem hypergeometric_count_variation_is_uniform_under_vanishing_sampling_fraction (N K r : ℕ) (hN : 0<N) (hKN : K≤N) (hr : r≤N) : countTV r (without N K r) (iid N K r) ≤ (r:ℝ)/((N:ℝ)-r+1) ∧ ∀ ε : ℝ, 0<ε → (r:ℝ)/(N:ℝ)≤ε/(1+ε) → countTV r (without N K r) (iid N K r)≤ε := by sorry

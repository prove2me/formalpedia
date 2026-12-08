-- Prove2me | Theorems.hex_c2.hex_08.Thm_LoeffenRenaud2010_Bridges_strict_dyadic_predecessor_limit
-- name    : LoeffenRenaud2010.Bridges.strict_dyadic_predecessor_limit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T15:25:08.88704+00:00
-- url     : https://prove2.me/theorems/c2088391-86ef-5b01-8e90-52a6b159db94
-- title:
--   Scaled dyadic terminal cells approach from the correct sides
-- statement:
--   The ceiling node lies at or above the stop and its predecessor lies strictly below it for any positive clock.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter Set
open scoped NNReal Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.strict_dyadic_predecessor_limit (s T : ℝ≥0) (hs : 0 < s) (hT : 0 < T) (hsT : s ≤ T) :
    let k (n : ℕ) := Nat.ceil (((s/T : ℝ≥0):ℝ)*(2:ℝ)^n)
    let a (n : ℕ) := ((k n-1 : ℕ) : ℝ≥0)/(2:ℝ≥0)^n*T
    let b (n : ℕ) := (k n : ℝ≥0)/(2:ℝ≥0)^n*T
    (∀ n, 0 < k n ∧ a n < s ∧ s ≤ b n ∧ b n ≤ T) ∧
    Tendsto a atTop (𝓝[<] s) ∧ Tendsto b atTop (𝓝[Ici s] s) := by
  sorry

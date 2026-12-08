-- Prove2me | Theorems.hex_5b.hex_f8.Thm_LoeffenRenaud2010_Bridges_sequence_limit_from_convergent_approximants
-- name    : LoeffenRenaud2010.Bridges.sequence_limit_from_convergent_approximants
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T11:40:43.395492+00:00
-- url     : https://prove2.me/theorems/5bf8bf96-708b-5c6e-b5c3-5ab18b2fb789
-- title:
--   Uniformly accurate convergent approximants give a convergent sequence
-- statement:
--   Use the approximation twice and the Cauchy property of a sufficiently accurate approximating sequence.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

open Filter
open scoped Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.sequence_limit_from_convergent_approximants (g : ℕ → ℝ)
    (hApprox : ∀ ε > 0, ∃ h : ℕ → ℝ, ∃ l : ℝ,
      Tendsto h atTop (𝓝 l) ∧ ∀ n, dist (g n) (h n) ≤ ε) :
    ∃ l : ℝ, Tendsto g atTop (𝓝 l) := by
  sorry

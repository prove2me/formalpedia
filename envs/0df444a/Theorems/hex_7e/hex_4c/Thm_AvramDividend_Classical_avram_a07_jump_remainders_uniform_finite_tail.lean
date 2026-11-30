-- Prove2me | Theorems.hex_7e.hex_4c.Thm_AvramDividend_Classical_avram_a07_jump_remainders_uniform_finite_tail
-- name    : AvramDividend.Classical.avram_a07_jump_remainders_uniform_finite_tail
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T12:16:40.935659+00:00
-- url     : https://prove2.me/theorems/7e4c3e48-bd99-5f21-aff8-15c7d9504ae4
-- title:
--   Uniform finite jump truncation for quadratically dominated remainders
-- statement:
--   A single finite set of jump times controls all signed remainders dominated by a common multiple of squared jumps, with any larger finite set preserving the error bound. Use convergence of the complementary summable series and the absolute-sum bound.
-- source:
--   Protter (2005), Chapter II, Theorem 32, general jump case; finite jump selection and mesh isolation.

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Linarith
open Set Filter
open scoped Topology
noncomputable section

theorem AvramDividend.Classical.avram_a07_jump_remainders_uniform_finite_tail {ι : Type*} (J : ι → ℝ) (K : ℝ)
    (hJ : Summable (fun t => (J t)^2)) (hK : 0 ≤ K) :
    ∀ ε : ℝ, 0 < ε → ∃ A : Finset ι, ∀ B : Finset ι, A ⊆ B →
      ∀ R : ι → ℝ, (∀ t, |R t| ≤ K*(J t)^2) →
        Summable R ∧ |(∑' t, R t) - ∑ t ∈ B, R t| < ε := by sorry

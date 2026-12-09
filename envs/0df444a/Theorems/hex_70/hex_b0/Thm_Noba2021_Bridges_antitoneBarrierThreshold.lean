-- Prove2me | Theorems.hex_70.hex_b0.Thm_Noba2021_Bridges_antitoneBarrierThreshold
-- name    : Noba2021.Bridges.antitoneBarrierThreshold
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T13:08:05.063381+00:00
-- url     : https://prove2.me/theorems/70b0e7c4-4700-5b7f-b75b-3526140b4d10
-- title:
--   Infimum of an antitone barrier threshold
-- statement:
--   For an antitone function tending to zero at infinity and positive multiplier, the positive threshold set is nonempty and bounded below; below its infimum the threshold fails and above it the threshold holds.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Mathlib
open Set Filter
open scoped Topology
set_option autoImplicit false

theorem Noba2021.Bridges.antitoneBarrierThreshold (f : ℝ → ℝ) (β : ℝ) (hβ : 0 < β)
    (hanti : AntitoneOn f (Ioi 0)) (hlim : Tendsto f atTop (𝓝 0)) :
    let S := {b : ℝ | 0 < b ∧ β * f b ≤ 1}
    let a := sInf S
    S.Nonempty ∧ BddBelow S ∧ 0 ≤ a ∧
      (∀ b > 0, b < a → 1 < β * f b) ∧
      (∀ b > a, β * f b ≤ 1) := by sorry

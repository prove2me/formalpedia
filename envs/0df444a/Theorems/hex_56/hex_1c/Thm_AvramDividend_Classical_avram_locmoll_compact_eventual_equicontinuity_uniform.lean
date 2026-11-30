-- Prove2me | Theorems.hex_56.hex_1c.Thm_AvramDividend_Classical_avram_locmoll_compact_eventual_equicontinuity_uniform
-- name    : AvramDividend.Classical.avram_locmoll_compact_eventual_equicontinuity_uniform
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T11:34:23.47646+00:00
-- url     : https://prove2.me/theorems/561c392e-77a3-43be-93b1-89d94c87d751
-- title:
--   Pointwise convergence and eventual equicontinuity on a compact set imply uniform convergence
-- statement:
--   Pointwise convergence and eventual equicontinuity on a compact set imply uniform convergence
-- source:
--   Uniform small-time generator convergence and predictable masked bias 1eb9bc98-adbe-47be-abb8-d36439de3a51

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem AvramDividend.Classical.avram_locmoll_compact_eventual_equicontinuity_uniform
    {ι : Type*} (l : Filter ι) (S : Set ℝ) (hS : IsCompact S)
    (F : ι → ℝ → ℝ) (G : ℝ → ℝ)
    (hG : ContinuousOn G S)
    (hp : ∀ x ∈ S, Tendsto (fun i => F i x) l (𝓝 (G x)))
    (he : ∀ ε > (0 : ℝ), ∃ d > (0 : ℝ), ∀ᶠ i in l,
      ∀ x ∈ S, ∀ y ∈ S, dist x y < d → |F i x - F i y| < ε) :
    ∀ ε > (0 : ℝ), ∀ᶠ i in l, ∀ x ∈ S, |F i x-G x| < ε := by sorry

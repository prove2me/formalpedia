-- Prove2me | Theorems.hex_4d.hex_99.Thm_spectralTail_holL_ge
-- name    : spectralTail_holL_ge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:00:49.665831+00:00
-- url     : https://prove2.me/theorems/4d99f363-843a-5c45-84d1-4bd7ee8529cf
-- title:
--   spectral Tail hol L ge: spectral Tail hol L ge
-- statement:
--   Uniform lower bound for the spectral tails near a positive radius.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L1658-L1721
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L1658-L1721

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)
set_option maxHeartbeats 1000000

theorem spectralTail_holL_ge (hG : DifferentiableOn ℂ G (ball 0 1)) (hinj : InjOn G (ball 0 1))
    (hk : 0 < k) (m : ℕ) {r₀ : ℝ} (hr₀ : r₀ ∈ Ioo (0 : ℝ) 1) :
    ∃ c > 0, ∃ η > 0, ∀ s ∈ Ico (0 : ℝ) 1, |s - r₀| < η → ∀ k' : ℝ, |k' - k| < η →
      ENNReal.ofReal c ≤ spectralTail m (holL G k' s) := by sorry

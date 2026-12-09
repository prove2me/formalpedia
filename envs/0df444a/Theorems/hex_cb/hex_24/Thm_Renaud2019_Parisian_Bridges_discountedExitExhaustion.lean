-- Prove2me | Theorems.hex_cb.hex_24.Thm_Renaud2019_Parisian_Bridges_discountedExitExhaustion
-- name    : Renaud2019.Parisian.Bridges.discountedExitExhaustion
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:48:14.220487+00:00
-- url     : https://prove2.me/theorems/cb24cd41-8217-5569-a140-611d3bc86f14
-- title:
--   Discounted integrals exhaust the upper passage
-- statement:
--   Integrate the increasing events on which the upper clock precedes the lower clock. Every finite upper time is included eventually and the infinite-time integrand vanishes.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

open MeasureTheory Filter Set
open scoped ENNReal Topology

theorem Renaud2019.Parisian.Bridges.discountedExitExhaustion {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T : Ω → ℝ≥0∞) (A : ℕ → Ω → ℝ≥0∞)
    (hT : Measurable T) (hA : ∀ n, Measurable (A n))
    (hm : ∀ ω, Monotone (fun n => A n ω))
    (hfin : ∀ ω, T ω < ⊤ → ∃ n, T ω < A n ω)
    (g : Ω → ℝ≥0∞) (hg : Measurable g) (htop : ∀ ω, T ω = ⊤ → g ω = 0) :
    Tendsto (fun n => ∫⁻ ω, (if T ω < A n ω then g ω else 0) ∂P) atTop
      (𝓝 (∫⁻ ω, g ω ∂P)) := by sorry

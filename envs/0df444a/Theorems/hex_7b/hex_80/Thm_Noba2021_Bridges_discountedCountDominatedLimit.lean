-- Prove2me | Theorems.hex_7b.hex_80.Thm_Noba2021_Bridges_discountedCountDominatedLimit
-- name    : Noba2021.Bridges.discountedCountDominatedLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:34:15.27826+00:00
-- url     : https://prove2.me/theorems/7b8049de-6b20-55c2-b514-2a567b1f37cf
-- title:
--   Discounted count dominated limit excluding cycle epochs
-- statement:
--   The geometric discounted mass dominates the normalized perturbations in time and probability. The double dominated convergence allows failure at the countably many switching epochs of each path.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_79.hex_ee.Thm_Noba2021_Bridges_discountedCountingLaplace
import Theorems.hex_bd.hex_f2.Thm_Noba2021_Bridges_expectedDiscountedRenewalMass
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 600000

theorem Noba2021.Bridges.discountedCountDominatedLimit {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (q : ℝ) (hq : 0 < q)
    (T : ℕ → Ω → WithTop ℝ≥0) (hT : ∀ i, Measurable (T i))
    (hS : Summable (fun i => ∫ ω, disc q (T i ω) ∂P))
    (A : ℕ → Ω → ℝ → ℝ≥0∞)
    (hM : ∀ n, Measurable (fun z : Ω × ℝ => A n z.1 z.2)) :
    let C (ω : Ω) (t : ℝ) :=
      ∑' i, if T i ω ≤ (t.toNNReal:WithTop ℝ≥0) then (1:ℝ≥0∞) else 0
    (∀ᵐ ω ∂P, ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)),
      (∀ n, A n ω t ≤ C ω t) ∧ Tendsto (fun n => A n ω t) atTop (𝓝 (C ω t))) →
    Tendsto (fun n => ∫⁻ ω, ∫⁻ t in Ici (0:ℝ),
        ENNReal.ofReal (q*Real.exp (-q*t))*A n ω t ∂volume ∂P) atTop
      (𝓝 (ENNReal.ofReal (∑' i, ∫ ω, disc q (T i ω) ∂P))) := by sorry

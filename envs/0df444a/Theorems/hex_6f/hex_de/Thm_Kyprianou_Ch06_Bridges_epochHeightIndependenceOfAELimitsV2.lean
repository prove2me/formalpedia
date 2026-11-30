-- Prove2me | Theorems.hex_6f.hex_de.Thm_Kyprianou_Ch06_Bridges_epochHeightIndependenceOfAELimitsV2
-- name    : Kyprianou.Ch06.Bridges.epochHeightIndependenceOfAELimitsV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T13:28:52.46559+00:00
-- url     : https://prove2.me/theorems/6fde0a63-4fd3-5f0a-9aea-d5ed45cbc2a5
-- title:
--   Independence of joint epoch-height limits
-- statement:
--   Use convergence in distribution of the two marginal laws and joint law. Continuity of probability-measure products and uniqueness of the weak limit identify the joint law as the product.
-- source:
--   Kyprianou (2006), Theorem 6.16

import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
set_option autoImplicit false

/-- Independence of two real epoch-height pairs survives almost-sure joint limits. -/
theorem Kyprianou.Ch06.Bridges.epochHeightIndependenceOfAELimitsV2 {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    [IsProbabilityMeasure P] (F G : Nat → Omega → Real × Real)
    (f g : Omega → Real × Real)
    (hF : ∀ n, AEMeasurable (F n) P) (hG : ∀ n, AEMeasurable (G n) P)
    (hi : ∀ n, IndepFun (F n) (G n) P)
    (hf : ∀ᵐ w ∂P, Tendsto (fun n => F n w) atTop (𝓝 (f w)))
    (hg : ∀ᵐ w ∂P, Tendsto (fun n => G n w) atTop (𝓝 (g w))) :
    IndepFun f g P := by
  sorry

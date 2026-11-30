-- Prove2me | Theorems.hex_d0.hex_4c.Thm_Convexity_coeFn_sum_smul
-- name    : Convexity.coeFn_sum_smul
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:15:01.093838+00:00
-- url     : https://prove2.me/theorems/d04c37c4-a06f-4076-b104-5c1591dca897
-- title:
--   Convexity: coe Fn sum smul
-- statement:
--   The source theorem `Convexity.coeFn_sum_smul` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/ConvexWeights.lean#L82-L90

import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.MeasureTheory.Function.LpSpace.Basic


/-
# Lemmas on StdSimplex
-/


variable {R : Type*} [PartialOrder R] [Semiring R] [IsStrictOrderedRing R] {M N P : Type*}

open Convexity

open StdSimplex

open MeasureTheory
open scoped ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Type*} [MeasurableSpace Ω]

theorem Convexity.coeFn_sum_smul {μ : Measure Ω} {p : ℝ≥0∞} (s : Finset ℕ) (c : ℕ → ℝ)
    {h : ℕ → Ω → E} (hmem : ∀ m, MemLp (h m) p μ) :
    ⇑(∑ m ∈ s, c m • (hmem m).toLp (h m)) =ᵐ[μ] ∑ m ∈ s, c m • h m := by sorry

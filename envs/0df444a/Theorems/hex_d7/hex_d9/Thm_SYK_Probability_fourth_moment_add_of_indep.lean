-- Prove2me | Theorems.hex_d7.hex_d9.Thm_SYK_Probability_fourth_moment_add_of_indep
-- name    : SYK.Probability.fourth_moment_add_of_indep
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:03:40.328137+00:00
-- url     : https://prove2.me/theorems/d7d9c427-46dc-57c8-84eb-31988d099845
-- title:
--   Probability: fourth moment add of indep
-- statement:
--   The fourth-moment addition formula for independent centered variables.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/IndependentMoments.lean#L32-L132
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/IndependentMoments.lean#L32-L132

module
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Integration
public import Definitions.hex_34.hex_03.Def_SYK_Probability_IndependentMoments
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open SYK SYK.Probability

theorem SYK.Probability.fourth_moment_add_of_indep {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hX : MemLp X 4 μ) (hY : MemLp Y 4 μ)
    (hXY : IndepFun X Y μ)
    (hXmean : (∫ ω, X ω ∂μ) = 0)
    (hYmean : (∫ ω, Y ω ∂μ) = 0) :
    (∫ ω, (X ω + Y ω) ^ 4 ∂μ) =
      (∫ ω, X ω ^ 4 ∂μ) +
        6 * (∫ ω, X ω ^ 2 ∂μ) * (∫ ω, Y ω ^ 2 ∂μ) +
        (∫ ω, Y ω ^ 4 ∂μ) := by sorry

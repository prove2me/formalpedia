-- Prove2me | Theorems.hex_a8.hex_b9.Thm_SYK_CLT_normalizedGaussianSquares_fourth_moment
-- name    : SYK.CLT.normalizedGaussianSquares_fourth_moment
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:10:24.157939+00:00
-- url     : https://prove2.me/theorems/a8b9c9cb-619e-500f-83d6-1e9c44bcf09c
-- title:
--   CLT: normalized Gaussian Squares fourth moment
-- statement:
--   The normalized quadratic Gaussian sum has a uniformly bounded fourth moment.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Quadratic/IndependentFourthMoment.lean#L163-L187
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Quadratic/IndependentFourthMoment.lean#L163-L187

module
public import Definitions.hex_12.hex_3d.Def_SYK_CLT_Quadratic_GaussianQuadraticObservable
public import Mathlib.Algebra.Order.Star.Real
public import Definitions.hex_fc.hex_c4.Def_SYK_CLT_Quadratic_GaussianFourthMoment
public import Definitions.hex_34.hex_03.Def_SYK_Probability_IndependentMoments
public import Definitions.hex_e8.hex_b9.Def_SYK_CLT_Quadratic_IndependentFourthMoment
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open SYK.GaussianChaos
open SYK SYK.CLT
variable {ι : Type*} [Fintype ι]

theorem SYK.CLT.normalizedGaussianSquares_fourth_moment
    (hcard : 0 < Fintype.card ι) :
    (∫ g : ι → ℝ,
      ((Real.sqrt (Fintype.card ι : ℝ))⁻¹ *
        ∑ i : ι, centeredGaussianSquare (g i)) ^ 4
      ∂gaussianCouplings ι) =
      3 + 12 / (Fintype.card ι : ℝ) := by sorry

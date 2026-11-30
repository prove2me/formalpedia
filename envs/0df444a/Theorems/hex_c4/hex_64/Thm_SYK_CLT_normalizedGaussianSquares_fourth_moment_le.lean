-- Prove2me | Theorems.hex_c4.hex_64.Thm_SYK_CLT_normalizedGaussianSquares_fourth_moment_le
-- name    : SYK.CLT.normalizedGaussianSquares_fourth_moment_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:11:42.601161+00:00
-- url     : https://prove2.me/theorems/c464986b-f4b6-56d9-8826-42ddfbdc2d07
-- title:
--   CLT: normalized Gaussian Squares fourth moment le
-- statement:
--   The CLT construction uses the normalized Gaussian Squares fourth moment le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Quadratic/IndependentFourthMoment.lean#L189-L200
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Quadratic/IndependentFourthMoment.lean#L189-L200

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

theorem SYK.CLT.normalizedGaussianSquares_fourth_moment_le
    (hcard : 0 < Fintype.card ι) :
    (∫ g : ι → ℝ,
      ((Real.sqrt (Fintype.card ι : ℝ))⁻¹ *
        ∑ i : ι, centeredGaussianSquare (g i)) ^ 4
      ∂gaussianCouplings ι) ≤ 15 := by sorry

-- Prove2me | Theorems.hex_5d.hex_63.Thm_SYK_GaussianChaos_hermiteFiniteProjection_eq_starProjection
-- name    : SYK.GaussianChaos.hermiteFiniteProjection_eq_starProjection
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:10:18.789901+00:00
-- url     : https://prove2.me/theorems/5d634c60-180b-5ee8-aac5-bb0a4f15809a
-- title:
--   Gaussian Chaos: hermite Finite Projection eq star Projection
-- statement:
--   The coefficient formula is the orthogonal projection onto the finite
--   Hermite span.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/Orthogonality.lean#L308-L314
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/Orthogonality.lean#L308-L314

module
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Definitions.hex_23.hex_1b.Def_SYK_Probability_GaussianChaos_Basic
public import Mathlib.Algebra.Order.Star.Real
public import Definitions.hex_02.hex_55.Def_SYK_Probability_GaussianChaos_CoefficientIBP
public import Definitions.hex_f7.hex_82.Def_SYK_Probability_GaussianChaos_HermiteIBP
public import Definitions.hex_02.hex_05.Def_SYK_Probability_GaussianChaos_Orthogonality
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory
open scoped ComplexConjugate InnerProductSpace
open SYK SYK.GaussianChaos

theorem SYK.GaussianChaos.hermiteFiniteProjection_eq_starProjection {ι : Type*} [Fintype ι]
    (s : Finset (ι → ℕ)) (f : Lp ℝ 2 (gaussianCouplings ι)) :
    hermiteFiniteProjection s f = (hermiteFiniteSpan s).starProjection f := by sorry

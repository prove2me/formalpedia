-- Prove2me | Theorems.hex_54.hex_78.Thm_SYK_GaussianChaos_multiIndicesOfDegree_zero
-- name    : SYK.GaussianChaos.multiIndicesOfDegree_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:10:35.049522+00:00
-- url     : https://prove2.me/theorems/5478ec50-8d5d-5b29-a06d-854a3ad0f619
-- title:
--   Gaussian Chaos: multi Indices Of Degree zero
-- statement:
--   The unique degree-zero multi-index is zero.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/Orthogonality.lean#L493-L505
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/Orthogonality.lean#L493-L505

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

theorem SYK.GaussianChaos.multiIndicesOfDegree_zero {ι : Type*} [Fintype ι] :
    multiIndicesOfDegree (ι := ι) 0 = {0} := by sorry

-- Prove2me | Theorems.hex_7f.hex_05.Thm_SYK_GaussianChaos_hermiteLp_zero
-- name    : SYK.GaussianChaos.hermiteLp_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:10:40.745132+00:00
-- url     : https://prove2.me/theorems/7f053cb9-2e0b-58db-9296-61d1f7ec2a78
-- title:
--   Gaussian Chaos: hermite Lp zero
-- statement:
--   The degree-zero Hermite product is the constant one in Gaussian L².
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/Orthogonality.lean#L508-L516
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/Orthogonality.lean#L508-L516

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

theorem SYK.GaussianChaos.hermiteLp_zero {ι : Type*} [Fintype ι] :
    (hermiteLp (ι := ι) 0) = Lp.const 2 (gaussianCouplings ι) (1 : ℝ) := by sorry

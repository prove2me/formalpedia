-- Prove2me | Theorems.hex_6e.hex_e2.Thm_SYK_GaussianChaos_hermiteOrthonormal_coefficient
-- name    : SYK.GaussianChaos.hermiteOrthonormal_coefficient
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:09:34.050022+00:00
-- url     : https://prove2.me/theorems/6ee2c50e-7a7b-5162-8c1b-c9a9683e67bf
-- title:
--   Gaussian Chaos: hermite Orthonormal coefficient
-- statement:
--   A normalized basis coefficient is the manuscript's factorial coefficient.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/Orthogonality.lean#L357-L370
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/Orthogonality.lean#L357-L370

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

theorem SYK.GaussianChaos.hermiteOrthonormal_coefficient {ι : Type*} [Fintype ι]
    (α : ι → ℕ) (f : Lp ℝ 2 (gaussianCouplings ι)) :
    ⟪hermiteOrthonormal α, f⟫_ℝ • hermiteOrthonormal α =
      (⟪hermiteLp α, f⟫_ℝ /
        ∏ i : ι, ((α i).factorial : ℝ)) • hermiteLp α := by sorry

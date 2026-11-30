-- Prove2me | Theorems.hex_49.hex_f2.Thm_SYK_GaussianChaos_norm_sq_hermiteFiniteProjection
-- name    : SYK.GaussianChaos.norm_sq_hermiteFiniteProjection
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:09:37.272998+00:00
-- url     : https://prove2.me/theorems/49f29943-2f81-5b55-96ee-06e8614e92eb
-- title:
--   Gaussian Chaos: norm sq hermite Finite Projection
-- statement:
--   The squared norm of a finite Hermite projection is its factorial-weighted coefficient sum.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/Orthogonality.lean#L441-L457
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/Orthogonality.lean#L441-L457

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

theorem SYK.GaussianChaos.norm_sq_hermiteFiniteProjection {ι : Type*} [Fintype ι]
    (s : Finset (ι → ℕ)) (f : Lp ℝ 2 (gaussianCouplings ι)) :
    ‖hermiteFiniteProjection s f‖ ^ 2 =
      ∑ α ∈ s, |⟪hermiteLp α, f⟫_ℝ| ^ 2 /
        ∏ i : ι, ((α i).factorial : ℝ) := by sorry

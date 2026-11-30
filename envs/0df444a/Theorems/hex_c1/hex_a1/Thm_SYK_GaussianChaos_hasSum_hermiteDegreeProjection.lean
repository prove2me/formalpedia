-- Prove2me | Theorems.hex_c1.hex_a1.Thm_SYK_GaussianChaos_hasSum_hermiteDegreeProjection
-- name    : SYK.GaussianChaos.hasSum_hermiteDegreeProjection
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:09:36.731125+00:00
-- url     : https://prove2.me/theorems/c1a15de4-456e-5e7c-9924-b43617158def
-- title:
--   Gaussian Chaos: has Sum hermite Degree Projection
-- statement:
--   The degree-by-degree chaos sum converges in Gaussian `L²` once Hermite
--   density is available.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/Orthogonality.lean#L421-L438
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/Orthogonality.lean#L421-L438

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

theorem SYK.GaussianChaos.hasSum_hermiteDegreeProjection {ι : Type*} [Fintype ι]
    (hdense : (Submodule.span ℝ (Set.range (hermiteOrthonormal (ι := ι)))).topologicalClosure
      = ⊤)
    (f : Lp ℝ 2 (gaussianCouplings ι)) :
    HasSum (fun r : ℕ => hermiteDegreeProjection r f) f := by sorry

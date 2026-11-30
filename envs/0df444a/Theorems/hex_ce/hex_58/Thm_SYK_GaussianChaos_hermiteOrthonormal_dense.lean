-- Prove2me | Theorems.hex_ce.hex_58.Thm_SYK_GaussianChaos_hermiteOrthonormal_dense
-- name    : SYK.GaussianChaos.hermiteOrthonormal_dense
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:09:26.636675+00:00
-- url     : https://prove2.me/theorems/ce582069-4591-53f2-a463-6e3f3a213b81
-- title:
--   Gaussian Chaos: hermite Orthonormal dense
-- statement:
--   Normalized Hermite products form a complete family in Gaussian `L²`.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/PolynomialDensity.lean#L240-L243
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/PolynomialDensity.lean#L240-L243

module
public import Definitions.hex_ef.hex_34.Def_SYK_Probability_GaussianChaos_HermiteDensity
public import Definitions.hex_27.hex_d5.Def_SYK_Probability_GaussianConcentration_StandardGaussian
public import Definitions.hex_b3.hex_2f.Def_SYK_Probability_GaussianMomentDetermination
public import Definitions.hex_1e.hex_cf.Def_SYK_Probability_GaussianChaos_PolynomialDensity
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace
open SYK.Probability
open SYK SYK.GaussianChaos

theorem SYK.GaussianChaos.hermiteOrthonormal_dense {ι : Type*} [Fintype ι] :
    (Submodule.span ℝ (Set.range (hermiteOrthonormal (ι := ι)))).topologicalClosure
      = ⊤ := by sorry

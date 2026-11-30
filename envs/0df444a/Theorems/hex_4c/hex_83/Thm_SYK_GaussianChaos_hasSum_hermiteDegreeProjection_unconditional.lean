-- Prove2me | Theorems.hex_4c.hex_83.Thm_SYK_GaussianChaos_hasSum_hermiteDegreeProjection_unconditional
-- name    : SYK.GaussianChaos.hasSum_hermiteDegreeProjection_unconditional
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:11:19.780686+00:00
-- url     : https://prove2.me/theorems/4c83f2fa-3e5d-51a0-b098-01f10472fd58
-- title:
--   Gaussian Chaos: has Sum hermite Degree Projection unconditional
-- statement:
--   The sum of homogeneous chaos projections converges in Gaussian `L²`.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/PolynomialDensity.lean#L254-L257
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/PolynomialDensity.lean#L254-L257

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

theorem SYK.GaussianChaos.hasSum_hermiteDegreeProjection_unconditional {ι : Type*} [Fintype ι]
    (f : Lp ℝ 2 (gaussianCouplings ι)) :
    HasSum (fun r : ℕ => hermiteDegreeProjection r f) f := by sorry

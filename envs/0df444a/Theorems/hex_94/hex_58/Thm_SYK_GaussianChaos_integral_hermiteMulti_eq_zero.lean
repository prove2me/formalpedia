-- Prove2me | Theorems.hex_94.hex_58.Thm_SYK_GaussianChaos_integral_hermiteMulti_eq_zero
-- name    : SYK.GaussianChaos.integral_hermiteMulti_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:05:19.03157+00:00
-- url     : https://prove2.me/theorems/9458a541-6ad0-5ac2-bb41-13b794306849
-- title:
--   Gaussian Chaos: integral hermite Multi eq zero
-- statement:
--   Every Hermite polynomial of positive total degree has zero Gaussian mean.
--   This is the constant-test-function case of the finite-dimensional integration
--   by parts theorem.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/CoefficientIBP.lean#L58-L86
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/CoefficientIBP.lean#L58-L86

module
public import Definitions.hex_23.hex_1b.Def_SYK_Probability_GaussianChaos_Basic
public import Definitions.hex_f7.hex_82.Def_SYK_Probability_GaussianChaos_HermiteIBP
public import Definitions.hex_02.hex_55.Def_SYK_Probability_GaussianChaos_CoefficientIBP
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open SYK SYK.GaussianChaos
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
omit [DecidableEq ι]

theorem SYK.GaussianChaos.integral_hermiteMulti_eq_zero (α : ι → ℕ)
    (hα : 0 < ∑ i : ι, α i) :
    (∫ g, hermiteMulti α g ∂gaussianCouplings ι) = 0 := by sorry

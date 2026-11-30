-- Prove2me | Theorems.hex_9b.hex_cb.Thm_SYK_GaussianChaos_integrable_hermiteMulti_mul
-- name    : SYK.GaussianChaos.integrable_hermiteMulti_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:00:11.016008+00:00
-- url     : https://prove2.me/theorems/9bcb864d-7baa-556b-a7d3-a10bb53d0b86
-- title:
--   Gaussian Chaos: integrable hermite Multi mul
-- statement:
--   Pairings of two multivariate Hermite polynomials are integrable under the
--   standard product Gaussian measure.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/CoefficientIBP.lean#L91-L114
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/CoefficientIBP.lean#L91-L114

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

theorem SYK.GaussianChaos.integrable_hermiteMulti_mul (α β : ι → ℕ) :
    Integrable (fun g => hermiteMulti α g * hermiteMulti β g)
      (gaussianCouplings ι) := by sorry

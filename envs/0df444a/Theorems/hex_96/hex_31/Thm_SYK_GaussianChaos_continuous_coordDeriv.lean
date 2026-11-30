-- Prove2me | Theorems.hex_96.hex_31.Thm_SYK_GaussianChaos_continuous_coordDeriv
-- name    : SYK.GaussianChaos.continuous_coordDeriv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:59:30.838417+00:00
-- url     : https://prove2.me/theorems/96316689-4021-5679-9a97-911f5e17092e
-- title:
--   Gaussian Chaos: continuous coord Deriv
-- statement:
--   Continuity of a coordinate derivative of a continuously differentiable
--   function.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/HermiteIBP.lean#L215-L220
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/HermiteIBP.lean#L215-L220

module
public import Definitions.hex_23.hex_1b.Def_SYK_Probability_GaussianChaos_Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Definitions.hex_27.hex_d5.Def_SYK_Probability_GaussianConcentration_StandardGaussian
public import Definitions.hex_f7.hex_82.Def_SYK_Probability_GaussianChaos_HermiteIBP
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open SYK SYK.GaussianChaos
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem SYK.GaussianChaos.continuous_coordDeriv (i : ι) {f : (ι → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f) : Continuous (coordDeriv i f) := by sorry

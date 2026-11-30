-- Prove2me | Theorems.hex_d8.hex_42.Thm_SYK_GaussianChaos_coordDeriv_mul
-- name    : SYK.GaussianChaos.coordDeriv_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:57:17.420155+00:00
-- url     : https://prove2.me/theorems/d8424df6-2028-5137-a76c-5f9f0a46d53f
-- title:
--   Gaussian Chaos: coord Deriv mul
-- statement:
--   Product rule for the selected coordinate derivative.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/HermiteIBP.lean#L202-L211
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/HermiteIBP.lean#L202-L211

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

theorem SYK.GaussianChaos.coordDeriv_mul (i : ι) {f h : (ι → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f) (hh : ContDiff ℝ 1 h) (g : ι → ℝ) :
    coordDeriv i (fun x => f x * h x) g =
      coordDeriv i f g * h g + f g * coordDeriv i h g := by sorry

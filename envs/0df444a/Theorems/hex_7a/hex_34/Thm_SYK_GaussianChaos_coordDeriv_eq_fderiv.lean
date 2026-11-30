-- Prove2me | Theorems.hex_7a.hex_34.Thm_SYK_GaussianChaos_coordDeriv_eq_fderiv
-- name    : SYK.GaussianChaos.coordDeriv_eq_fderiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:57:15.814024+00:00
-- url     : https://prove2.me/theorems/7a34a1dd-9e66-548b-85c3-5dcd2b24045c
-- title:
--   Gaussian Chaos: coord Deriv eq fderiv
-- statement:
--   Identify the slice derivative with the Fréchet derivative in the selected
--   coordinate when the function is continuously differentiable.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/HermiteIBP.lean#L38-L45
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/HermiteIBP.lean#L38-L45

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

theorem SYK.GaussianChaos.coordDeriv_eq_fderiv (i : ι)
    {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (g : ι → ℝ) :
    coordDeriv i f g = (fderiv ℝ f g) (Pi.single i 1) := by sorry

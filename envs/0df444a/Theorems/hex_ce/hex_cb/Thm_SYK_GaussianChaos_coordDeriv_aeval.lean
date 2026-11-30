-- Prove2me | Theorems.hex_ce.hex_cb.Thm_SYK_GaussianChaos_coordDeriv_aeval
-- name    : SYK.GaussianChaos.coordDeriv_aeval
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:59:47.365424+00:00
-- url     : https://prove2.me/theorems/cecbc32d-77ba-5669-95ba-f0b0cf5273ee
-- title:
--   Gaussian Chaos: coord Deriv aeval
-- statement:
--   A coordinate derivative of a polynomial depending on that coordinate alone.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/HermiteIBP.lean#L469-L473
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/HermiteIBP.lean#L469-L473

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
omit [Fintype ι]

theorem SYK.GaussianChaos.coordDeriv_aeval (i : ι) (p : Polynomial ℤ) (g : ι → ℝ) :
    coordDeriv i (fun h => Polynomial.aeval (h i) p) g =
      Polynomial.aeval (g i) (Polynomial.derivative p) := by sorry

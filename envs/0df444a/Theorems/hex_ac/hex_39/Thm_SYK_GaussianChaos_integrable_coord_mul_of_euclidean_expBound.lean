-- Prove2me | Theorems.hex_ac.hex_39.Thm_SYK_GaussianChaos_integrable_coord_mul_of_euclidean_expBound
-- name    : SYK.GaussianChaos.integrable_coord_mul_of_euclidean_expBound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:59:34.719105+00:00
-- url     : https://prove2.me/theorems/ac39e557-d20f-51c0-a986-58fbefd2dfbd
-- title:
--   Gaussian Chaos: integrable coord mul of euclidean exp Bound
-- statement:
--   The same bound remains integrable after multiplication by one Gaussian
--   coordinate.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/HermiteIBP.lean#L281-L303
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/HermiteIBP.lean#L281-L303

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
omit [DecidableEq ι]

theorem SYK.GaussianChaos.integrable_coord_mul_of_euclidean_expBound
    (h : (ι → ℝ) → ℝ) (hh : Continuous h) (i : ι)
    (C c : ℝ) (hc : 0 ≤ c) (hC : 0 ≤ C)
    (hb : ∀ g, |h g| ≤
      C * Real.exp (c * ‖(WithLp.toLp 2 g : EuclideanSpace ℝ ι)‖)) :
    Integrable (fun g => g i * h g)
      (Measure.pi fun _ : ι => gaussianReal 0 1) := by sorry

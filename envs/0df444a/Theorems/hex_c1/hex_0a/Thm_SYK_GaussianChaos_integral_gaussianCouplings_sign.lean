-- Prove2me | Theorems.hex_c1.hex_0a.Thm_SYK_GaussianChaos_integral_gaussianCouplings_sign
-- name    : SYK.GaussianChaos.integral_gaussianCouplings_sign
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:59:17.723423+00:00
-- url     : https://prove2.me/theorems/c10ad644-d0b3-5f3c-8354-ae9231e958f2
-- title:
--   Gaussian Chaos: integral gaussian Couplings sign
-- statement:
--   Flipping the sign of the coordinates is measure preserving for i.i.d. Gaussians.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/Basic.lean#L75-L95
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/Basic.lean#L75-L95

module
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
public import Definitions.hex_23.hex_1b.Def_SYK_Probability_GaussianChaos_Basic
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open MeasureTheory ProbabilityTheory
open SYK SYK.GaussianChaos

theorem SYK.GaussianChaos.integral_gaussianCouplings_sign {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (c : ι → ℝ)
    (hc : ∀ i, c i = 1 ∨ c i = -1) (F : (ι → ℝ) → E) :
    ∫ g, F (fun i => c i * g i) ∂gaussianCouplings ι = ∫ g, F g ∂gaussianCouplings ι := by sorry

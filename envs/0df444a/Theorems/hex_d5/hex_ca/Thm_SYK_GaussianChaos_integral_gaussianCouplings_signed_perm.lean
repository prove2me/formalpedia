-- Prove2me | Theorems.hex_d5.hex_ca.Thm_SYK_GaussianChaos_integral_gaussianCouplings_signed_perm
-- name    : SYK.GaussianChaos.integral_gaussianCouplings_signed_perm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:00:32.348148+00:00
-- url     : https://prove2.me/theorems/d5cadffe-161d-53e7-85f3-51981b959f69
-- title:
--   Gaussian Chaos: integral gaussian Couplings signed perm
-- statement:
--   A signed permutation of i.i.d. Gaussian coordinates preserves expectation.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/Basic.lean#L119-L129
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/Basic.lean#L119-L129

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

theorem SYK.GaussianChaos.integral_gaussianCouplings_signed_perm {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : ι ≃ ι) (c : ι → ℝ) (hc : ∀ i, c i = 1 ∨ c i = -1)
    (F : (ι → ℝ) → E) :
    ∫ g, F (fun i => c i * g (e i)) ∂gaussianCouplings ι =
      ∫ g, F g ∂gaussianCouplings ι := by sorry

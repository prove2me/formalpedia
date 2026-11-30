-- Prove2me | Theorems.hex_4d.hex_e6.Thm_SYK_Probability_mgf_eq_of_moments
-- name    : SYK.Probability.mgf_eq_of_moments
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:00:10.808768+00:00
-- url     : https://prove2.me/theorems/4de671c7-ec16-53bb-a2fe-8fd33f2fb4ec
-- title:
--   Probability: mgf eq of moments
-- statement:
--   Two real measures with all exponential moments have the same moment
--   generating function if their polynomial moments agree.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianMomentDetermination.lean#L23-L52
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianMomentDetermination.lean#L23-L52

module
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.MGFAnalytic
public import Definitions.hex_b3.hex_2f.Def_SYK_Probability_GaussianMomentDetermination
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open SYK SYK.Probability

theorem SYK.Probability.mgf_eq_of_moments {μ ν : Measure ℝ}
    (hμ : ∀ t : ℝ, Integrable (fun x : ℝ => Real.exp (t * x)) μ)
    (hν : ∀ t : ℝ, Integrable (fun x : ℝ => Real.exp (t * x)) ν)
    (hmom : ∀ n : ℕ, ∫ x : ℝ, x ^ n ∂μ = ∫ x : ℝ, x ^ n ∂ν) :
    mgf id μ = mgf id ν := by sorry

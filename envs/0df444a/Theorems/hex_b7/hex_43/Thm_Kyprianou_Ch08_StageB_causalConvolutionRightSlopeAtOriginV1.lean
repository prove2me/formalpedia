-- Prove2me | Theorems.hex_b7.hex_43.Thm_Kyprianou_Ch08_StageB_causalConvolutionRightSlopeAtOriginV1
-- name    : Kyprianou.Ch08.StageB.causalConvolutionRightSlopeAtOriginV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T10:47:07.982903+00:00
-- url     : https://prove2.me/theorems/b743afd4-e532-5c47-abe2-16e970873a63
-- title:
--   Origin slope of a causal scale convolution
-- statement:
--   For two nonnegative, nondecreasing, right-continuous scale profiles, the causal convolution divided by its positive endpoint tends to the product of their values at zero as the endpoint decreases to zero.
-- source:
--   Kyprianou, Introductory Lectures on Fluctuations of Lévy Processes with Applications (2006), Chapter 8, Exercise 8.5(ii) (supporting lemma).

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open MeasureTheory Filter Set Topology

/-- The first-order term at the origin of a causal convolution of right-continuous scales. -/

theorem Kyprianou.Ch08.StageB.causalConvolutionRightSlopeAtOriginV1 (f g : ℝ → ℝ)
    (hf : ContinuousOn f (Ici 0)) (hg : ContinuousOn g (Ici 0))
    (hmf : MonotoneOn f (Ici 0)) (hmg : MonotoneOn g (Ici 0))
    (hf0 : 0 ≤ f 0) (hg0 : 0 ≤ g 0) :
    Tendsto (fun x : ℝ => (∫ s in Ioc 0 x, f s * g (x - s)) / x)
      (𝓝[>] (0 : ℝ)) (𝓝 (f 0 * g 0)) := by sorry

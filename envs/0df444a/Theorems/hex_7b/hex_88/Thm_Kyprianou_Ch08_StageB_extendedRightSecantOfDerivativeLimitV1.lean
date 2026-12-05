-- Prove2me | Theorems.hex_7b.hex_88.Thm_Kyprianou_Ch08_StageB_extendedRightSecantOfDerivativeLimitV1
-- name    : Kyprianou.Ch08.StageB.extendedRightSecantOfDerivativeLimitV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T10:46:54.631789+00:00
-- url     : https://prove2.me/theorems/7b88e338-e6a4-5e26-ae26-0d66b446c873
-- title:
--   Endpoint secant limit from an extended interior derivative limit
-- statement:
--   For a real function continuous on the nonnegative half-line and differentiable on its interior, any extended-real right limit of its derivative at zero is the right limit of the corresponding secants from zero.
-- source:
--   Kyprianou, Introductory Lectures on Fluctuations of Lévy Processes with Applications (2006), Chapter 8, Exercise 8.5(ii) (supporting lemma).

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Instances.EReal.Lemmas

open Filter Set Topology

/-- An extended limit of interior derivatives is the same limit for endpoint secants. -/

theorem Kyprianou.Ch08.StageB.extendedRightSecantOfDerivativeLimitV1 (f : ℝ → ℝ) (L : EReal)
    (hc : ContinuousOn f (Ici 0))
    (hd : DifferentiableOn ℝ f (Ioi 0))
    (hL : Tendsto (fun y : ℝ => ((deriv f y : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    Tendsto (fun x : ℝ => (((f x - f 0) / x : ℝ) : EReal))
      (𝓝[>] (0 : ℝ)) (𝓝 L) := by sorry

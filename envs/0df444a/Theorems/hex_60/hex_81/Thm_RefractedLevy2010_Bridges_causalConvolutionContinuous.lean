-- Prove2me | Theorems.hex_60.hex_81.Thm_RefractedLevy2010_Bridges_causalConvolutionContinuous
-- name    : RefractedLevy2010.Bridges.causalConvolutionContinuous
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T10:26:06.473197+00:00
-- url     : https://prove2.me/theorems/60815882-46a6-5f68-8364-b8a9b67abb59
-- title:
--   Continuity of causal convolution for half-line continuous functions
-- statement:
--   Extend the functions continuously by clamping negative arguments to zero, then use continuity of the parameterized primitive. The extension leaves every nonnegative causal convolution unchanged.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Instances.Real.Lemmas

open MeasureTheory Set

theorem RefractedLevy2010.Bridges.causalConvolutionContinuous (f g : ℝ → ℝ)
    (hf : ContinuousOn f (Ici 0)) (hg : ContinuousOn g (Ici 0)) :
    ContinuousOn (fun x => ∫ s in (0 : ℝ)..x, f s * g (x - s)) (Ici 0)  := by sorry

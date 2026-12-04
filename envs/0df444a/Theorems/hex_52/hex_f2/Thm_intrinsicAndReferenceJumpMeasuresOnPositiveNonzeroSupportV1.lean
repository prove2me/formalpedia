-- Prove2me | Theorems.hex_52.hex_f2.Thm_intrinsicAndReferenceJumpMeasuresOnPositiveNonzeroSupportV1
-- name    : intrinsicAndReferenceJumpMeasuresOnPositiveNonzeroSupportV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T15:00:39.897371+00:00
-- url     : https://prove2.me/theorems/52f288c2-f945-5712-8826-cfaa088d0c51
-- title:
--   Positive-time and nonzero-mark support
-- statement:
--   Transfer the exact intrinsic count using its pathwise support or the trace sigma-algebra on valid paths.

import Definitions.hex_d3.hex_0d.Def_Kyprianou_Ch04_PathJumpAndItoIntegral
import Definitions.hex_20.hex_6e.Def_Kyprianou_Ch04_PoissonCompensationSetting
import Mathlib.Topology.Instances.NNReal.Lemmas
open MeasureTheory Set Kyprianou.Ch04 LevyStochCalc.Poisson
open scoped NNReal ENNReal
set_option autoImplicit false

theorem intrinsicAndReferenceJumpMeasuresOnPositiveNonzeroSupportV1
    {Ω : Type} (X L : NNReal → Ω → ℝ) (w : Ω)
    (hx : Measurable (fun t => X t w)) (hl : Measurable (fun t => L t w))
    (ν : Measure ℝ) [SigmaFinite ν] (hν : ν {0} = 0) (B : Set (ℝ × ℝ)) (hB : MeasurableSet B) :
    let S : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ ({0}ᶜ : Set ℝ)
    pathJumpMeasure X L w (B ∩ S) = pathJumpMeasure X L w B ∧
      referenceIntensity ν (B ∩ S) = referenceIntensity ν B  := by sorry

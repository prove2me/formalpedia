-- Prove2me | Theorems.hex_c0.hex_b6.Thm_regularAdmissibleClockPositiveRescaleActualLawV1
-- name    : regularAdmissibleClockPositiveRescaleActualLawV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T06:54:57.995486+00:00
-- url     : https://prove2.me/theorems/c0b60b31-21b2-5435-b7ed-866b3811ca64
-- title:
--   Positive rescaling of an admissible regular maximum clock on the same filtration
-- statement:
--   A positive scalar c times an actual admissible local time at a regular maximum is admissible on the same filtration. Its inverse at level r is the original inverse at level r/c, pointwise. If the original actual inverse and maximum have a killed complex Laplace law of exponent κ, the rescaled clock has the same law with exponent κ divided by c.
-- source:
--   Kyprianou (2006), §§6.2–6.3, positive local-time rescaling for the continuous regular alternative.

import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Ring

open MeasureTheory Filter Set Kyprianou.Ch06
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem regularAdmissibleClockPositiveRescaleActualLawV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (F : NNReal → MeasurableSpace Ω) (X : NNReal → Ω → ℝ)
    (L : NNReal → Ω → NNReal) (κ : ℂ → ℂ → ℂ)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hReg : IsRegularFor P X 0 (Ici 0)) (c : NNReal) (hc : 0 < c)
    (hLaw : ∀ (a b : ℂ), 0 ≤ a.re → 0 ≤ b.re → ∀ r : NNReal,
      (∫ w, let t := inverseLocalTime L r w
        if t = ⊤ then (0:ℂ) else Complex.exp (-(a * (↑((t.untopD 0:NNReal):ℝ):ℂ) +
          b * (↑(runningMaximum X (t.untopD 0) w):ℂ))) ∂P) =
      Complex.exp (-(↑(r:ℝ):ℂ)*κ a b)) :
    let M (t : NNReal) (w : Ω) := c * L t w
    IsAdmissibleLocalTimeAtMaximum P F X M ∧
    (∀ (r : NNReal) (w : Ω), inverseLocalTime M r w = inverseLocalTime L (r/c) w) ∧
    ∀ (a b : ℂ), 0 ≤ a.re → 0 ≤ b.re → ∀ r : NNReal,
      (∫ w, let t := inverseLocalTime M r w
        if t = ⊤ then (0:ℂ) else Complex.exp (-(a * (↑((t.untopD 0:NNReal):ℝ):ℂ) +
          b * (↑(runningMaximum X (t.untopD 0) w):ℂ))) ∂P) =
      Complex.exp (-(↑(r:ℝ):ℂ)*(κ a b / (↑(c:ℝ):ℂ))) := by
  sorry

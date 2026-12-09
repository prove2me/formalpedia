-- Prove2me | Theorems.hex_83.hex_52.Thm_Renaud2019_Parisian_Bridges_positiveAveragePrimitiveDominance
-- name    : Renaud2019.Parisian.Bridges.positiveAveragePrimitiveDominance
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:49:00.382417+00:00
-- url     : https://prove2.me/theorems/8352039f-09c7-5ccb-970b-11765219c324
-- title:
--   Positive average primitive dominance
-- statement:
--   The positive average primitive dominance step of the Parisian verification proof, under the stated hypotheses.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.positiveAveragePrimitiveDominance (l u ε x : ℝ) (hx : x ∈ Ioo l (u-ε))
    (H f k ρ : ℝ → ℝ) (hH : AntitoneOn H (Icc l u))
    (hf : ∀ y, 0 ≤ f y) (hk : Antitone k) (hρ : ∀ t > 0, 0 ≤ ρ t)
    (hI : ∀ y ∈ Icc l (u-ε), IntegrableOn (fun t => ρ t*H (y+t)) (Ioo 0 ε))
    (hfI : IntegrableOn (fun t => ρ t*f (x+t)) (Ioo 0 ε))
    (hkfI : IntegrableOn (fun t => ρ t*(k (x+t)*f (x+t))) (Ioo 0 ε))
    (G : ℝ)
    (hD : HasDerivAt (fun y => ∫ t in Ioo 0 ε, ρ t*H (y+t))
      (G-(∫ t in Ioo 0 ε, ρ t*(k (x+t)*f (x+t)))) x) :
    G ≤ k x*(∫ t in Ioo 0 ε, ρ t*f (x+t)) := by sorry

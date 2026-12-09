-- Prove2me | Theorems.hex_c5.hex_ba.Thm_Renaud2019_Parisian_Bridges_averageDerivativeOffOrigin
-- name    : Renaud2019.Parisian.Bridges.averageDerivativeOffOrigin
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:45:18.629627+00:00
-- url     : https://prove2.me/theorems/c5babb9d-279b-5797-b263-6aa89d6c268a
-- title:
--   Average derivative off origin
-- statement:
--   The average derivative off origin step of the Parisian verification proof, under the stated hypotheses.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Filter Set
open scoped NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.averageDerivativeOffOrigin (K k ρ : ℝ → ℝ) (M : ℝ≥0) (hK : LipschitzWith M K)
    (hk : Measurable k) (hρ : Measurable ρ)
    (ε x : ℝ) (hρI : IntegrableOn ρ (Ioo 0 ε))
    (hI : IntegrableOn (fun t => ρ t*K (x+t)) (Ioo 0 ε))
    (hD : ∀ s ≠ 0, HasDerivAt K (k s) s) :
    HasDerivAt (fun y => ∫ t in Ioo 0 ε, ρ t*K (y+t))
      (∫ t in Ioo 0 ε, ρ t*k (x+t)) x := by sorry

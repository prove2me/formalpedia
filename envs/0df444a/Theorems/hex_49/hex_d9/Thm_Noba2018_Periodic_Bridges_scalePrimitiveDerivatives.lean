-- Prove2me | Theorems.hex_49.hex_d9.Thm_Noba2018_Periodic_Bridges_scalePrimitiveDerivatives
-- name    : Noba2018.Periodic.Bridges.scalePrimitiveDerivatives
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:39:52.75197+00:00
-- url     : https://prove2.me/theorems/49d90227-d4da-5366-81a6-1c82ee96c2b5
-- title:
--   Derivatives of the first and second scale primitives
-- statement:
--   Apply the fundamental theorem of calculus at nonzero reserves for the first primitive, and everywhere for its continuous second primitive.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.scalePrimitiveDerivatives (V : ℝ → ℝ) (hV0 : ∀ t < 0, V t = 0)
    (hVpos : ∀ t, 0 ≤ t → 0 ≤ V t) (hVc : ContinuousOn V (Ici 0))
    (hVmon : MonotoneOn V (Ici 0)) :
    Continuous (Wbar V) ∧ (∀ t ≠ 0, HasDerivAt (Wbar V) (V t) t) ∧
    ∀ t, HasDerivAt (Wdouble V) (Wbar V t) t := by sorry

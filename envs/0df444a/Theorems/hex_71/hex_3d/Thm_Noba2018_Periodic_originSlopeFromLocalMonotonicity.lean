-- Prove2me | Theorems.hex_71.hex_3d.Thm_Noba2018_Periodic_originSlopeFromLocalMonotonicity
-- name    : Noba2018.Periodic.originSlopeFromLocalMonotonicity
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:02:22.557496+00:00
-- url     : https://prove2.me/theorems/713d58ed-dc1b-58e3-bfc4-4ed4be49c4f9
-- title:
--   Relate the origin secant and derivative limits
-- statement:
--   Relate the origin secant and derivative limits.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Instances.EReal.Lemmas

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology _root_.Classical
noncomputable section
set_option autoImplicit false

/-- The right derivative and right secant have the same extended-real liminf
when the derivative is monotone or antitone on an initial open interval. -/

theorem Noba2018.Periodic.originSlopeFromLocalMonotonicity (W : ℝ → ℝ) (a : ℝ) (ha : 0 < a)
    (hc : ContinuousOn W (Ici 0))
    (hd : ∀ x > 0, DifferentiableAt ℝ W x)
    (hm : MonotoneOn (deriv W) (Ioo 0 a) ∨ AntitoneOn (deriv W) (Ioo 0 a)) :
    derivZeroPlus W = rightSlopeZero W := by sorry

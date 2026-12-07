-- Prove2me | Theorems.hex_60.hex_2d.Thm_Kyprianou_Ch10_LampertiRepair_actual_killed_copy_joint_moments
-- name    : Kyprianou.Ch10.LampertiRepair.actual_killed_copy_joint_moments
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T14:49:40.909811+00:00
-- url     : https://prove2.me/theorems/602dd9c6-eaf3-57af-84a8-0fdf276e2bb0
-- title:
--   The fresh genuine killed driver has all finite section and joint exponential moments
-- statement:
--   Use the exact original finite-section exponential moment and a uniform bound on each finite integration window.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Set Filter Function Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.actual_killed_copy_joint_moments {ξ : Type} [MeasurableSpace ξ]
    (X : Levy.PositiveJumpPaths ξ)
    (hXJ : Measurable (fun u : Time × ξ => X.path u.1 u.2))
    (ζ : ξ → Mass) (hζ : Measurable ζ)
    (T : Mechanism.Parameters) (hExp : HasKilledLaplaceExponent X ζ T)
    (q : Time) :
    let Q := X.law 0
      let G (u : ℝ × ξ) :=
      let t := Real.toNNReal u.1
      if (t : Mass) < ζ u.2 then Real.exp (-((q : ℝ) * X.path t u.2)) else 0
    Measurable G ∧ (∀ t, Integrable (fun z => G (t,z)) Q) ∧
    (∀ a b : ℝ, Integrable G ((volume.restrict (Ioc a b)).prod Q)) := by sorry

-- Prove2me | Theorems.hex_7f.hex_65.Thm_Kyprianou_Ch10_LampertiRepair_volterra_laplace_affine_from_characteristics
-- name    : Kyprianou.Ch10.LampertiRepair.volterra_laplace_affine_from_characteristics
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T18:21:37.010639+00:00
-- url     : https://prove2.me/theorems/7f6567fc-a4ed-5af0-a1c2-e2d28460ff86
-- title:
--   The branching characteristic identifies an affine Laplace solution
-- statement:
--   Compare the bounded population transform along the positive characteristic with the scalar affine solution.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.volterra_laplace_affine_from_characteristics {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Time → Ω → Mass) (hY : Measurable (fun z : Time × Ω => Y z.1 z.2))
    (hRight : ∀ᵐ w ∂P, ∀ t : Time, ContinuousWithinAt (fun s => Y s w) (Ici t) t)
    (x : ℝ) (ψ : ℝ → ℝ)
    (hVol : ∀ (q : ℝ), 0 < q → ∀ t : Time,
      (∫ w, (expNegMass (Real.toNNReal q) (Y t w)).toReal ∂P) =
        Real.exp (-(q*x)) + ψ q *
          (∫ s in Ioc (0 : ℝ) (t : ℝ), ∫ w,
            (Y (Real.toNNReal s) w).toReal * Real.exp (-(q*(Y (Real.toNNReal s) w).toReal)) ∂P))
    (q T H : ℝ) (hq : 0 < q) (hT : 0 ≤ T) (hTH : T < H)
    (y : ℝ → ℝ) (hy0 : y 0 = q)
    (hy : ∀ t ∈ Icc 0 H, 0 < y t ∧ HasDerivWithinAt y (-(ψ (y t))) (Icc 0 H) t) :
    (∫ w, (expNegMass (Real.toNNReal q) (Y (Real.toNNReal T) w)).toReal ∂P) =
      Real.exp (-(y T*x)) := by
  sorry

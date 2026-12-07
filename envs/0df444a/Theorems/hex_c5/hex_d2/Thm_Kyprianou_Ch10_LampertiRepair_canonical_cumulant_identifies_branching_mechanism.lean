-- Prove2me | Theorems.hex_c5.hex_d2.Thm_Kyprianou_Ch10_LampertiRepair_canonical_cumulant_identifies_branching_mechanism
-- name    : Kyprianou.Ch10.LampertiRepair.canonical_cumulant_identifies_branching_mechanism
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T18:49:22.290347+00:00
-- url     : https://prove2.me/theorems/c5d2ebb4-b58d-5f3e-840d-7f8db47183ea
-- title:
--   The canonical population cumulant identifies the branching mechanism including zero
-- statement:
--   First transfer the affine transform along each positive characteristic, then extend the integral equation and differentiate at zero.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.canonical_cumulant_identifies_branching_mechanism {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (T : Mechanism.Parameters)
    (hψ : Continuous (fun z : ℝ => Mechanism.psi T z.toNNReal))
    (F : Time → Time → Time → ℝ)
    (hF : ∀ x t : Time, Continuous (F x t) ∧ Antitone (F x t) ∧ ∀ q, F x t q ∈ Icc 0 1)
    (hMeas : ∀ q : Time, Measurable (fun t : ℝ => F 1 (Real.toNNReal t) q))
    (hZero : ∀ t q, F 0 t q = 1)
    (hLap : ∀ x t q : Time, laplace Y x t q = ENNReal.ofReal (F x t q))
    (hFlow : ∀ q H : ℝ, 0 < q → 0 ≤ H →
      ∃ y : ℝ → ℝ, y 0 = q ∧ ∀ t ∈ Icc 0 H, 0 < y t ∧
        HasDerivWithinAt y (-(Mechanism.psi T (Real.toNNReal (y t)))) (Icc 0 H) t)
    (hChar : ∀ (x : Time), 0 < x → ∀ (q t H : ℝ), 0 < q → 0 ≤ t → t < H →
      ∀ y : ℝ → ℝ, y 0 = q →
      (∀ s ∈ Icc 0 H, 0 < y s ∧ HasDerivWithinAt y
        (-(Mechanism.psi T (Real.toNNReal (y s)))) (Icc 0 H) s) →
      F x (Real.toNNReal t) (Real.toNNReal q) = Real.exp (-(y t*(x : ℝ)))) :
    HasIdentifiedMechanism Y T := by
  sorry

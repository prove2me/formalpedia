-- Prove2me | Theorems.hex_76.hex_0e.Thm_Kyprianou_Ch06_WorkerC1_greedyMeshLimitClockProperties
-- name    : Kyprianou.Ch06.WorkerC1.greedyMeshLimitClockProperties
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T23:16:10.415133+00:00
-- url     : https://prove2.me/theorems/760eb0bb-723b-5063-a6dd-fcbf834005a0
-- title:
--   Locally uniform vanishing-weight greedy mesh limits have continuous adapted flat paths
-- statement:
--   For actual strict delayed maximum-contact meshes with positive delays, stopping epochs and weights tending to zero, any almost surely locally uniform finite limit of the weighted counts is adapted, continuous, increasing, zero initially and constant on contact-free intervals.
-- source:
--   Kyprianou (2006), Theorem 6.7; Kingman/Bertoin regenerative-set normalised delayed contact construction.

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.RingTheory.FilteredAlgebra.Basic
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06


open Set ProbabilityTheory
open scoped Topology

theorem Kyprianou.Ch06.WorkerC1.greedyMeshLimitClockProperties
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X)
    (hF : IsFiltration F ∧ IsRightContinuousFiltration F)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      MeasurableSet[F t] A)
    (d c : Nat → NNReal)
    (T : Nat → Nat → Omega → WithTop NNReal)
    (L : NNReal → Omega → NNReal)
    (hd : ∀ n, 0 < d n)
    (hc : Tendsto c atTop (nhds 0))
    (hT0 : ∀ n w, T n 0 w = 0)
    (hRec : ∀ n i w, T n (i+1) w =
      sInf ((fun r : NNReal => (r : WithTop NNReal)) ''
        {r | T n i w + (d n : WithTop NNReal) < (r : WithTop NNReal) ∧
          r ∈ MaximumContactTimes X w}))
    (hStop : ∀ n i, IsStopTime F (T n i))
    (hConv : ∀ᵐ w ∂P, ∀ b : NNReal, ∀ e : Real, 0 < e →
      ∃ N : Nat, ∀ n ≥ N, ∀ t : NNReal, t ≤ b →
        dist (c n * ({i : Nat | T n i w ≤ (t : WithTop NNReal)}.ncard : NNReal))
          (L t w) < e) :
    (∀ t, Measurable[F t] (L t)) ∧
    (∀ᵐ w ∂P, Continuous (fun t => L t w) ∧
      Monotone (fun t => L t w) ∧ L 0 w = 0 ∧
      ∀ a b : NNReal, a ≤ b →
        MaximumContactTimes X w ∩ Ioc a b = ∅ → L a w = L b w) := by
  sorry

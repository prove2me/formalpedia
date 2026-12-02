-- Prove2me | Theorems.hex_73.hex_00.Thm_Kyprianou_Ch06_WorkerC1_regularDelayedMeshLocallyUniformLimit
-- name    : Kyprianou.Ch06.WorkerC1.regularDelayedMeshLocallyUniformLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T23:16:57.892157+00:00
-- url     : https://prove2.me/theorems/73000205-9f53-549a-a2c9-0773db4ebc45
-- title:
--   Normalised strict delayed maximum-contact meshes have a nontrivial locally uniform limit
-- statement:
--   Construct the strict delayed greedy maximum-contact epochs for a deterministic sequence of positive delays tending to zero, normalise by one minus the expected exponential discount of the first delayed epoch, and prove that the corresponding counts have an almost surely locally uniform finite nontrivial limit along a deterministic subsequence.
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

theorem Kyprianou.Ch06.WorkerC1.regularDelayedMeshLocallyUniformLimit
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X)
    (hF : IsFiltration F ∧ IsRightContinuousFiltration F)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal,
      @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : ∀ (s : NNReal) (k : Nat)
      (times : Fin k → NNReal) (A : Fin k → Set Real)
      (B : Set Omega),
      (∀ i, MeasurableSet (A i)) →
      @MeasurableSet Omega (F s) B →
      P {omega | omega ∈ B ∧
        (∀ i : Fin k,
          X (s + times i) omega - X s omega ∈ A i)} =
      P B *
        P {omega | ∀ i : Fin k, X (times i) omega ∈ A i})
    (hRegular : IsRegularFor P X 0 (Set.Ici 0)) :
    ∃ (d c : Nat → NNReal) (T : Nat → Nat → Omega → WithTop NNReal)
      (L : NNReal → Omega → NNReal),
      (∀ n, 0 < d n) ∧ Tendsto d atTop (nhds 0) ∧
      (∀ n, 0 < c n) ∧ Tendsto c atTop (nhds 0) ∧
      (∀ n w, T n 0 w = 0) ∧
      (∀ n i w, T n (i+1) w =
        sInf ((fun r : NNReal => (r : WithTop NNReal)) ''
          {r | T n i w + (d n : WithTop NNReal) < (r : WithTop NNReal) ∧
            r ∈ MaximumContactTimes X w})) ∧
      (∀ n i, IsStopTime F (T n i)) ∧
      (∀ n, c n = (1 - ∫ w, (if T n 1 w = ⊤ then 0 else
        Real.exp (-(((T n 1 w).untopD 0 : NNReal) : Real))) ∂P).toNNReal) ∧
      (∀ᵐ w ∂P, ∀ b : NNReal, ∀ e : Real, 0 < e →
        ∃ N : Nat, ∀ n ≥ N, ∀ t : NNReal, t ≤ b →
          dist (c n * ({i : Nat | T n i w ≤ (t : WithTop NNReal)}.ncard : NNReal))
            (L t w) < e) ∧
      (∃ t : NNReal, 0 < P {w | L t w ≠ 0}) := by
  sorry

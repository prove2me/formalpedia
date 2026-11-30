-- Prove2me | Theorems.hex_a7.hex_b3.Thm_Kyprianou_Ch06_WorkerC1_normalisedContactMeshUniformSubsequence
-- name    : Kyprianou.Ch06.WorkerC1.normalisedContactMeshUniformSubsequence
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T23:37:57.526537+00:00
-- url     : https://prove2.me/theorems/a7b36d00-3a37-53dc-801c-7a89b7e0cc3b
-- title:
--   Discounted potential estimates imply a nontrivial locally uniform subsequence of unweighted counts
-- statement:
--   Given the discounted moment and residual estimates for normalised strict delayed maximum-contact meshes with vanishing weights, there is a deterministic strictly increasing subsequence along which the unweighted counts converge almost surely uniformly on compact time intervals to a finite nontrivial clock. Use finite-grid first crossing of the discrepancy, a countable dense grid, Borel Cantelli and summation by parts.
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

theorem Kyprianou.Ch06.WorkerC1.normalisedContactMeshUniformSubsequence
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
    (d c : Nat → NNReal) (T : Nat → Nat → Omega → WithTop NNReal)
    (hd : ∀ n, 0 < d n) (hc : ∀ n, 0 < c n)
    (hclim : Tendsto c atTop (nhds 0))
    (hT0 : ∀ n w, T n 0 w = 0)
    (hRec : ∀ n i w, T n (i+1) w =
      sInf ((fun r : NNReal => (r : WithTop NNReal)) ''
        {r | T n i w + (d n : WithTop NNReal) < (r : WithTop NNReal) ∧
          r ∈ MaximumContactTimes X w}))
    (hStop : ∀ n i, IsStopTime F (T n i))
    (hNorm : ∀ n, c n = (1 - ∫ w, (if T n 1 w = ⊤ then 0 else
        Real.exp (-(((T n 1 w).untopD 0 : NNReal) : Real))) ∂P).toNNReal)
    (hEst :
    let D (n i : Nat) (w : Omega) : Real :=
      if T n i w = ⊤ then 0 else Real.exp (-(((T n i w).untopD 0 : NNReal) : Real))
    let V (n : Nat) (w : Omega) : Real := (c n : Real) * ∑' i, D n i w
    let Z (n : Nat) (t : NNReal) (w : Omega) : Real :=
      (c n : Real) * ∑' i, if T n i w ≤ (t : WithTop NNReal) then D n i w else 0
    (∀ n, Integrable (V n) P ∧ Integrable (fun w => (V n w)^2) P ∧
      (∫ w, V n w ∂P) = 1 ∧ (∫ w, (V n w)^2 ∂P) ≤ 2) ∧
    (∀ n m, (∫ w, (V n w - V m w)^2 ∂P) ≤ 2 * ((c n : Real) + c m)) ∧
    (∀ n t, Measurable[F t] (Z n t) ∧ Integrable (Z n t) P ∧
      (∫ w, Z n t w ∂P) ≥ 1 - Real.exp (-(t : Real))) ∧
    (∀ n m t E, MeasurableSet[F t] E →
      |∫ w in E, Z n t w - Z m t w ∂P| ≤
        (∫ w in E, |V n w - V m w| ∂P) + ((c n : Real) + c m) * P.real E)) :
    ∃ (k : Nat → Nat) (L : NNReal → Omega → NNReal), StrictMono k ∧
      (∀ᵐ w ∂P, ∀ b : NNReal, ∀ e : Real, 0 < e →
        ∃ N : Nat, ∀ n ≥ N, ∀ t : NNReal, t ≤ b →
          dist (c (k n) * ({i : Nat | T (k n) i w ≤ (t : WithTop NNReal)}.ncard : NNReal))
            (L t w) < e) ∧
      (∃ t : NNReal, 0 < P {w | L t w ≠ 0}) := by
  sorry

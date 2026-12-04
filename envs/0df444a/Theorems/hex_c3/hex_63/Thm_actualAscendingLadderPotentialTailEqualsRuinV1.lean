-- Prove2me | Theorems.hex_c3.hex_63.Thm_actualAscendingLadderPotentialTailEqualsRuinV1
-- name    : actualAscendingLadderPotentialTailEqualsRuinV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T15:52:35.008154+00:00
-- url     : https://prove2.me/theorems/c363218c-1d25-53da-8ffd-a902b2b51451
-- title:
--   actualAscendingLadderPotentialTailEqualsRuinV1
-- statement:
--   Automatically extracted helper theorem actualAscendingLadderPotentialTailEqualsRuinV1 from oversized parent candidate fad1015198408ba08ca8e3603c0e402b77d1cd83009725a0552b207c74889224.
-- source:
--   candidate-decomposition:ec206d21-3083-4fd0-a1ed-658452e9e426:fad1015198408ba08ca8e3603c0e402b77d1cd83009725a0552b207c74889224

import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
import Mathlib
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal Topology
open MeasureTheory Set
open scoped ENNReal
open MeasureTheory Filter
open scoped NNReal ENNReal
open Set Kyprianou.Ch06 Kyprianou.Ch05
open scoped Topology

theorem actualAscendingLadderPotentialTailEqualsRuinV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (F : NNReal → MeasurableSpace Omega)
    (Lup : NNReal → Omega → NNReal)
    (q : ℝ)
    (hX : IsRealLevyProcess P X)
    (hDriftsDown : ∀ᵐ w ∂P, Tendsto (fun t : NNReal => X t w) atTop atBot)
    (hLocalTime : Kyprianou.Ch06.IsAdmissibleLocalTimeAtMaximum
      P F X Lup)
    (hSurv : ∀ r : NNReal,
      (∫ w, if inverseLocalTime Lup r w = ⊤ then (0:ℝ) else 1 ∂P) =
        Real.exp (-(r : ℝ) * q))
    (hq : 0 < q) :
    ∃ U : Measure ℝ, IsFiniteMeasure U ∧
      (∀ B : Set ℝ, MeasurableSet B →
      U B = ∫⁻ r : ℝ in Ici 0,
        P {w | let tau := inverseLocalTime Lup r.toNNReal w
          tau ≠ ⊤ ∧ runningMaximum X (tau.untopD 0) w ∈ B} ∂volume) ∧
      (∀ x : ℝ, 0 ≤ x → P {omega | Kyprianou.Ch05.PassageFinite
         X (fun _ => (⊤ : WithTop NNReal)) x omega} =
           ENNReal.ofReal (q) * U (Ioi x)) := by sorry

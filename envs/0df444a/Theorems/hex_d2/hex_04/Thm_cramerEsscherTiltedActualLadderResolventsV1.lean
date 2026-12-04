-- Prove2me | Theorems.hex_d2.hex_04.Thm_cramerEsscherTiltedActualLadderResolventsV1
-- name    : cramerEsscherTiltedActualLadderResolventsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T15:52:35.160248+00:00
-- url     : https://prove2.me/theorems/d2046ece-fa10-5792-87a8-8f39c2f86557
-- title:
--   cramerEsscherTiltedActualLadderResolventsV1
-- statement:
--   Automatically extracted helper theorem cramerEsscherTiltedActualLadderResolventsV1 from oversized parent candidate fad1015198408ba08ca8e3603c0e402b77d1cd83009725a0552b207c74889224.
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

theorem cramerEsscherTiltedActualLadderResolventsV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (F : NNReal → MeasurableSpace Omega)
    (Lup : NNReal → Omega → NNReal)
    (b : Real) (sigma2 : NNReal) (Pi : Measure Real)
    (psi kappa : Real → Real)
    (nu : Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet
      P X b sigma2 Pi)
    (hNoMonotonePaths :
      (¬ ∀ᵐ omega ∂P, Monotone (fun t : NNReal => X t omega)) ∧
      (¬ ∀ᵐ omega ∂P, Monotone (fun t : NNReal => -X t omega)))
    (hDriftsDown : ∀ᵐ omega ∂P,
      Tendsto (fun t : NNReal => X t omega) atTop atBot)
    (hNu : 0 < nu)
    (hMGF : ∀ theta : Real, 0 ≤ theta → theta ≤ nu →
      (∫ omega, Real.exp (theta * X 1 omega) ∂P) =
        Real.exp (psi theta))
    (hCramer : psi nu = 0)
    (hNonLattice : Pi Set.univ < ⊤ →
      ∀ delta : Real, 0 < delta →
        0 < Pi {x : Real | ∀ k : Int, x ≠ delta * (k : Real)})
    (hLocalTime : Kyprianou.Ch06.IsAdmissibleLocalTimeAtMaximum
      P F X Lup)
    (hAscLaplace : ∀ theta : Real, -nu ≤ theta →
      ∀ t : NNReal,
      (∫ omega,
        let tau := Kyprianou.Ch06.inverseLocalTime Lup t omega
        if tau = ⊤ then (0 : Real)
        else Real.exp (-theta *
          Kyprianou.Ch06.runningMaximum X (tau.untopD 0) omega) ∂P) =
        Real.exp (-(t : Real) * kappa theta))

    (U : Measure ℝ) [IsFiniteMeasure U]
    (hU : ∀ B : Set ℝ, MeasurableSet B →
      U B = ∫⁻ r : ℝ in Ici 0,
        P {w | let tau := inverseLocalTime Lup r.toNNReal w
          tau ≠ ⊤ ∧ runningMaximum X (tau.untopD 0) w ∈ B} ∂volume)
    (hKilling : 0 < kappa 0) :
    ∃ A : Measure ℝ, IsProbabilityMeasure A ∧
      A (Iio 0) = 0 ∧ Kyprianou.Ch05.NonLatticeMeasure A ∧
      kappa (-nu) = 0 ∧
      (∀ h : ℝ, 0 < h → 0 < kappa (-nu+h) - kappa (-nu) ∧
        (∫⁻ y, ENNReal.ofReal (Real.exp (-h*y)) ∂A) =
          (ENNReal.ofReal (1 + (kappa (-nu+h) - kappa (-nu))))⁻¹ ∧
        (∫⁻ y, ENNReal.ofReal (Real.exp (-h*y))
          ∂(U.withDensity (fun y => ENNReal.ofReal (Real.exp (nu*y))))) =
          (ENNReal.ofReal (kappa (-nu+h) - kappa (-nu)))⁻¹) := by sorry

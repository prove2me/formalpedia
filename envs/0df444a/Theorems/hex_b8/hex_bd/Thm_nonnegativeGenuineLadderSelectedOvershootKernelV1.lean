-- Prove2me | Theorems.hex_b8.hex_bd.Thm_nonnegativeGenuineLadderSelectedOvershootKernelV1
-- name    : nonnegativeGenuineLadderSelectedOvershootKernelV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T00:15:59.657021+00:00
-- url     : https://prove2.me/theorems/b8bd52dc-83d9-528c-8863-1a49be06e88c
-- title:
--   Selected overshoots of a genuine nonnegative ladder use its joint Lévy tail kernel
-- statement:
--   The selected positive own-height overshoot of the genuine bivariate ladder, with both chronological time coordinates in measurable bands, has the common ascending renewal tail formula.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.5

import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Instances.NNReal.Lemmas
import Theorems.hex_76.hex_01.Thm_Kyprianou_Ch05_exercise54CorrelatedBivariateQuadrupleLawV2
import Theorems.hex_56.hex_cb.Thm_bivariateOwnCrossingMarginalAtSelectedTimeSetsV1
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Definitions.hex_c3.hex_a8.Def_Kyprianou_Ch06_BivariateSubordinator
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Mathlib.Topology.Order.LeftRightLim
open Set Filter MeasureTheory
open scoped ENNReal NNReal
set_option autoImplicit false
open Set Filter MeasureTheory ProbabilityTheory Kyprianou.Ch05
open Filter Set MeasureTheory Kyprianou.Ch06 Kyprianou.Ch05
open scoped NNReal Topology

theorem nonnegativeGenuineLadderSelectedOvershootKernelV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : NNReal → Ω → NNReal × NNReal) (E : Ω → WithTop NNReal)
    (eta dT dH : ℝ) (ν : Measure (ℝ × ℝ)) (U : Measure (NNReal × ℝ))
    (hZ : Kyprianou.Ch06.IsBivariateSubordinator P Z)
    (hBiv : IsKilledBivariateSubordinator P (fun t w => ((Z t w).1:ℝ))
      (fun t w => ((Z t w).2:ℝ)) E eta dT dH ν)
    (hStat : ∀ s t : NNReal,
      P.map (fun w => (((Z (s+t) w).1:ℝ)-(Z s w).1,((Z (s+t) w).2:ℝ)-(Z s w).2)) =
        P.map (fun w => (((Z t w).1:ℝ),((Z t w).2:ℝ))))
    (hInd : ∀ (n : ℕ) (ts : Fin (n+1) → NNReal), Monotone ts →
      iIndepFun (fun i : Fin n => fun w =>
        (((Z (ts i.succ) w).1:ℝ)-(Z (ts i.castSucc) w).1,
          ((Z (ts i.succ) w).2:ℝ)-(Z (ts i.castSucc) w).2)) P)
    (hNoZero : ν {((0:ℝ),(0:ℝ))} = 0)
    (hPot : IsBivariateKilledPotential P (fun t w => ((Z t w).1:ℝ))
      (fun t w => ((Z t w).2:ℝ)) E (U.map (fun u => ((u.1:ℝ),u.2))))
    (At As : Set NNReal) (hAt : MeasurableSet At) (hAs : MeasurableSet As)
    (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    let f (t : NNReal) (w : Ω) : ℝ := (Z t w).1
    let g (t : NNReal) (w : Ω) : ℝ := (Z t w).2
    let fl (t : NNReal) (w : Ω) := Function.leftLim (fun r => f r w) t
    let gl (t : NNReal) (w : Ω) := Function.leftLim (fun r => g r w) t
    let toR (z : NNReal) : ℝ := z
    let nν := ν.map (fun z : ℝ × ℝ => (z.1.toNNReal,z.2))
    let V := (U.restrict (Prod.fst ⁻¹' As)).map Prod.snd
    P {w | let t := passageFiniteTime g E x w
      PassageFinite g E x w ∧
      f t w-fl t w ∈ toR '' At ∧ fl t w ∈ toR '' As ∧
      x-gl t w ∈ Icc 0 x ∧ y < g t w-x} =
    ∫⁻ z in Icc 0 x, nν {v | v.1 ∈ At ∧ y+x-z < v.2} ∂V := by sorry

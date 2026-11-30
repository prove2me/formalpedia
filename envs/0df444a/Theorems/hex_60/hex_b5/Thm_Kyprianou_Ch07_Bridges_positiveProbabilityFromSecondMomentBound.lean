-- Prove2me | Theorems.hex_60.hex_b5.Thm_Kyprianou_Ch07_Bridges_positiveProbabilityFromSecondMomentBound
-- name    : Kyprianou.Ch07.Bridges.positiveProbabilityFromSecondMomentBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T23:13:57.697704+00:00
-- url     : https://prove2.me/theorems/60b5d1fc-be48-5193-a1aa-f659332aaa87
-- title:
--   A second-moment bound gives a uniform positive event probability
-- statement:
--   Apply the proved Paley–Zygmund inequality at half the strictly positive finite first moment. The threshold event is contained in the positive set, and the assumed quadratic second-moment bound gives a lower probability of one over four times the constant.
-- source:
--   Erickson (1973), Lemmas 1–3.

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic
open MeasureTheory Filter Set
open scoped ENNReal NNReal BigOperators Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.Bridges.positiveProbabilityFromSecondMomentBound {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (Z : Omega → ENNReal) (hZ : Measurable Z) (A : Set Omega)
    (hA : ∀ w, 0<Z w → w∈A)
    (m : ENNReal) (hm : m=∫⁻ w,Z w ∂P) (hm0 : 0<m) (hmf : m<⊤)
    (C : ENNReal) (hC : 0<C) (hCf : C<⊤)
    (hsq : (∫⁻ w,Z w^2 ∂P)≤C*m^2) :
    (1/4:ENNReal)/C≤P A := by
  sorry

-- Prove2me | Theorems.hex_d9.hex_68.Thm_Kyprianou_Ch07_Bridges_renewalTruncatedMeanProductBounds
-- name    : Kyprianou.Ch07.Bridges.renewalTruncatedMeanProductBounds
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T22:56:30.543153+00:00
-- url     : https://prove2.me/theorems/d968c39d-c6f8-5045-b754-df6235531c41
-- title:
--   Erickson truncated mean times renewal function bound
-- statement:
--   For each path truncate each spacing at the positive level and include it if its preceding renewal epoch does not exceed that level. The pathwise stopped-sum estimate bounds the total between the level and twice the level because the epochs diverge. Tonelli and the Chapter 5 pair law express the expectation of the total as the truncated first moment times the renewal measure of the closed interval from zero to the level. No finite-mean assumption is needed.
-- source:
--   Erickson (1973), Lemma 1, equation (4.13).

import Definitions.hex_c0.hex_c9.Def_Kyprianou_Ch05_RenewalEpochProcess
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch05
open scoped ENNReal BigOperators Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.Bridges.renewalTruncatedMeanProductBounds {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (Z : Nat → Omega → Real) (F : Measure Real)
    (hR : IsRenewalEpochProcess P Z F)
    (hDiv : ∀ᵐ w ∂P, Tendsto (fun n : Nat => renewalEpoch Z n w) atTop atTop)
    (t : Real) (ht : 0<t) :
    let m := ∫⁻ z, ENNReal.ofReal (min z t) ∂F
    let U := renewalMeasure F (Icc 0 t)
    ENNReal.ofReal t ≤ m*U ∧ m*U ≤ ENNReal.ofReal (2*t) := by
  sorry

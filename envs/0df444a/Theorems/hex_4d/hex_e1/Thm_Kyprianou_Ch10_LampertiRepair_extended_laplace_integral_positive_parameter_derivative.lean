-- Prove2me | Theorems.hex_4d.hex_e1.Thm_Kyprianou_Ch10_LampertiRepair_extended_laplace_integral_positive_parameter_derivative
-- name    : Kyprianou.Ch10.LampertiRepair.extended_laplace_integral_positive_parameter_derivative
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T13:38:50.732205+00:00
-- url     : https://prove2.me/theorems/4de114a6-9e55-5737-9280-190b5abb31c4
-- title:
--   The extended Laplace integral has its positive parameter derivative
-- statement:
--   Keep the infinite-state kernel zero and dominate the finite-mass derivative uniformly on a positive parameter strip.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.extended_laplace_integral_positive_parameter_derivative {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (Z : Ω → Mass) (hz : Measurable Z) (q : ℝ) (hq : 0 < q) :
    HasDerivAt (fun a : ℝ => ∫ w, (expNegMass (Real.toNNReal a) (Z w)).toReal ∂P)
      (-(∫ w, (Z w).toReal * (expNegMass (Real.toNNReal q) (Z w)).toReal ∂P)) q := by sorry

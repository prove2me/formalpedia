-- Prove2me | Theorems.hex_53.hex_7d.Thm_Kyprianou_Ch10_LampertiRepair_extended_laplace_mean_continuous_in_parameter
-- name    : Kyprianou.Ch10.LampertiRepair.extended_laplace_mean_continuous_in_parameter
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T14:04:41.21787+00:00
-- url     : https://prove2.me/theorems/537de306-1011-5670-96fa-82949f4b8886
-- title:
--   The extended Laplace mean is continuous and decreasing in the parameter
-- statement:
--   Bounded convergence includes parameter zero; the infinite-state test remains zero.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.extended_laplace_mean_continuous_in_parameter {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → Mass) (hz : Measurable Z) :
    let F (q : Time) := ∫ w, (expNegMass q (Z w)).toReal ∂P
    Continuous F ∧ Antitone F ∧ ∀ q : Time, F q ∈ Icc (0 : ℝ) 1 := by sorry

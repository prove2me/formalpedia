-- Prove2me | Theorems.hex_70.hex_cd.Thm_Kyprianou_Ch10_LampertiRepair_finite_population_real_laplace_continuous_in_parameter
-- name    : Kyprianou.Ch10.LampertiRepair.finite_population_real_laplace_continuous_in_parameter
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T05:23:05.334905+00:00
-- url     : https://prove2.me/theorems/70cd2db7-381f-5b15-a772-a88ac3fac6f8
-- title:
--   Finite population mixtures have continuous Laplace parameters
-- statement:
--   Use the uniform unit bound and observe that the contribution of the infinite state stays zero, even at parameter zero.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.finite_population_real_laplace_continuous_in_parameter
    (μ : Measure Mass) [IsFiniteMeasure μ] :
    ContinuousOn (fun a : ℝ => ∫ m, (if m = ⊤ then 0 else Real.exp (-(a*m.toReal))) ∂μ) (Ici 0) := by sorry

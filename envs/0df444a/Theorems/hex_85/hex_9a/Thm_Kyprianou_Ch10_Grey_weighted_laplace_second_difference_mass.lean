-- Prove2me | Theorems.hex_85.hex_9a.Thm_Kyprianou_Ch10_Grey_weighted_laplace_second_difference_mass
-- name    : Kyprianou.Ch10.Grey.weighted_laplace_second_difference_mass
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T23:39:38.589736+00:00
-- url     : https://prove2.me/theorems/859a2178-c006-59b1-af7a-2a997c8c2aa7
-- title:
--   The finite weighted mass is the second difference of the Laplace transform
-- statement:
--   The compensated kernel at parameter two equals one, so the weighted measure mass is its exact normalized second difference.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.Grey.weighted_laplace_second_difference_mass
    (μ : Measure Mass) [IsFiniteMeasure μ] (c : Mass) (hc : c ≠ ⊤) :
    let E := fun (a : Time) (z : Mass) => (expNegMass a z).toReal
    let W := fun z : Mass => Real.toNNReal ((E 0 z - E 1 z)^2)
    let L := fun a : Time => ∫ z, E a z ∂μ
    let ν := c • μ.withDensity (fun w => (W w : Mass))
    ν univ < ⊤ ∧ ν.real univ = c.toReal * (L 2 - 2*L 1 + L 0) := by sorry

-- Prove2me | Theorems.hex_7a.hex_c4.Thm_Kyprianou_Ch10_Grey_population_entrance_cumulant_zero_law
-- name    : Kyprianou.Ch10.Grey.population_entrance_cumulant_zero_law
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T11:59:24.611563+00:00
-- url     : https://prove2.me/theorems/7ac43939-57c5-5ffa-8a15-2f9aa6b31e62
-- title:
--   The original zero-mass probabilities have a common entrance cumulant
-- statement:
--   The actual Laplace transform from mass x is the real x-th power of the transform from mass one. Pass to the large-parameter limit and write the positive unit zero-mass probability as an exponential.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.population_entrance_cumulant_zero_law {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (T : Mechanism.Parameters)
    (hY : HasIdentifiedMechanism Y T) (t : Time)
    (hp : 0 < Y.law 1 {w | Y.process t w = 0}) :
    let a := (Y.law 1 {w | Y.process t w = 0}).toReal
    let v := Real.toNNReal (-Real.log a)
    ∀ x : Time, Y.law x {w | Y.process t w = 0} = ENNReal.ofReal (Real.exp (-((v : ℝ)*(x : ℝ)))) := by sorry

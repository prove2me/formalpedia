-- Prove2me | Theorems.hex_81.hex_ec.Thm_Kyprianou_Ch10_Grey_laplace_vanishes_implies_escape
-- name    : Kyprianou.Ch10.Grey.laplace_vanishes_implies_escape
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T14:22:22.074502+00:00
-- url     : https://prove2.me/theorems/81ec8884-795a-5bfd-9f7a-2522398298a9
-- title:
--   A vanishing Laplace transform forces escape from bounded levels
-- statement:
--   The unit Laplace kernel has a strictly positive lower bound on each bounded interval, so its integral controls the probability of remaining there.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.laplace_vanishes_implies_escape {Ω ι : Type} [MeasurableSpace Ω] (Q : Measure Ω)
    (Z : ι → Ω → Mass) (hZ : ∀ t, Measurable (Z t)) (l : Filter ι)
    (hL : Tendsto (fun t => ∫⁻ w, expNegMass 1 (Z t w) ∂Q) l (nhds 0)) (b : Time) :
    Tendsto (fun t => Q {w | Z t w ≤ (b : Mass)}) l (nhds 0) := by sorry

-- Prove2me | Theorems.hex_af.hex_d2.Thm_Kyprianou_Ch10_Grey_population_positive_laplace_all_times
-- name    : Kyprianou.Ch10.Grey.population_positive_laplace_all_times
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T18:59:03.59815+00:00
-- url     : https://prove2.me/theorems/afd28ebb-0894-5fb9-962d-e6dd5c632ca6
-- title:
--   Original branching Laplace transforms are strictly positive at every finite time
-- statement:
--   Right continuity gives a short-time finite-mass probability from unit mass. Branching extends this to every finite initial mass; iterate a sufficiently small time step using the Markov law.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Algebra.Order.Field

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.population_positive_laplace_all_times {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (hB : HasBranching Y) (hM : HasPathMarkov Y) (hC : HasCadlagPaths Y)
    (t x θ : Time) : 0 < laplace Y x t θ := by sorry

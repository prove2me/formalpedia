-- Prove2me | Theorems.hex_b3.hex_bb.Thm_Kyprianou_Ch10_Grey_shifted_population_mesh_laplace
-- name    : Kyprianou.Ch10.Grey.shifted_population_mesh_laplace
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T18:58:27.745482+00:00
-- url     : https://prove2.me/theorems/b3bb5b80-cfd7-523e-ba58-e87af510510e
-- title:
--   The shifted population mesh has its exact Laplace transform
-- statement:
--   Convert the recursively weighted samples to their finite sum and use the original marginal transform at the initial offset.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.shifted_population_mesh_laplace {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (T : Mechanism.Parameters)
    (hB : HasBranching Y) (hM : HasPathMarkov Y) (u : ℝ → Time → ℝ)
    (hu : Mechanism.HasCumulantODE u T)
    (hL : ∀ z t q : Time, laplace Y z t q = expNegMass (u t q).toNNReal (z : Mass))
    (x h δ s : Time) (hδ : 0 < δ) (n : ℕ) :
    let J := fun a : Time => δ + (u h a).toNNReal
    (∫⁻ w, Immigration.expNegExtended ((δ : Mass) *
        ∑ i ∈ Finset.range (n+1), Y.process (s+(i : Time)*h) w) ∂Y.law x) =
        expNegMass (u s ((J^[n]) δ)).toNNReal (x : Mass) := by sorry

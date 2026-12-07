-- Prove2me | Theorems.hex_4b.hex_2c.Thm_Kyprianou_Ch10_Grey_finite_horizon_size_biased_laws_compatible
-- name    : Kyprianou.Ch10.Grey.finite_horizon_size_biased_laws_compatible
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T11:48:13.000032+00:00
-- url     : https://prove2.me/theorems/4b2c2e4e-0c22-59a7-a099-b187982c6738
-- title:
--   The finite-time size-biased population laws are compatible
-- statement:
--   The original-law scaled population martingale has constant initial mean. Its normalized densities define probability laws whose restrictions agree on the earlier history. This does not assume a global law on an arbitrary sample space.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (populationDensity)

theorem Kyprianou.Ch10.Grey.finite_horizon_size_biased_laws_compatible {Ω : Type} [m : MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (ρ : ℝ) (x : Time) (hx : 0 < x) (F : Filtration Time m)
    (h : OriginalLawMartingaleClause Y F ρ x) :
    let Q := fun t => (Y.law x).withDensity (populationDensity Y ρ x t)
    (∀ t : Time, IsProbabilityMeasure (Q t)) ∧
      ∀ (s t : Time), s ≤ t → ∀ A : Set Ω, MeasurableSet[F s] A → Q t A = Q s A := by sorry

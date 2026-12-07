-- Prove2me | Theorems.hex_64.hex_c7.Thm_Kyprianou_Ch10_Grey_reconstructed_population_survives_forever
-- name    : Kyprianou.Ch10.Grey.reconstructed_population_survives_forever
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T14:37:26.717499+00:00
-- url     : https://prove2.me/theorems/64c7f623-dde1-5078-9ff7-1b422c3cfa0f
-- title:
--   The reconstructed canonical conditioned path never hits zero
-- statement:
--   For each integer horizon the canonical countable early observations inherit a strictly positive lower bound from the actual tilt. Every dyadic approximation of a fixed earlier time eventually belongs to such a horizon, so reconstruction is positive simultaneously at all times.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (populationDensity)

theorem Kyprianou.Ch10.Grey.reconstructed_population_survives_forever {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (T : Mechanism.Parameters)
    (hM : HasPathMarkov Y) (hY : HasIdentifiedMechanism Y T) (ρ : ℝ) (x : Time)
    (ν : Measure (Time → Mass))
    (hLaw : ∀ n : Time, ν.map (fun p => fun s : Iic n => p s) =
        ((Y.law x).withDensity (populationDensity Y ρ x n)).map
          (fun w => fun s : Iic n => Y.process s.1 w)) :
    let d := fun (t : Time) (n : ℕ) => (Nat.ceil ((t : ℝ)*(2 : ℝ)^n) : Time) / (2 : Time)^n
    let R := fun (p : Time → Mass) (t : Time) =>
      limsup (fun n : ℕ => p (min (d t n) (t+1))) atTop
    ∀ᵐ p ∂ν, ∀ t : Time, R p t ≠ 0 := by sorry

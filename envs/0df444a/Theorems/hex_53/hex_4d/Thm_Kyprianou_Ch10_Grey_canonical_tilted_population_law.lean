-- Prove2me | Theorems.hex_53.hex_4d.Thm_Kyprianou_Ch10_Grey_canonical_tilted_population_law
-- name    : Kyprianou.Ch10.Grey.canonical_tilted_population_law
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T20:30:25.971613+00:00
-- url     : https://prove2.me/theorems/534dc5b1-f7f9-5ec6-a59b-336dd9027f23
-- title:
--   The actual size-biased CSBP restrictions have a canonical path-law realization
-- statement:
--   Use the true population martingale for compatibility, and identify both entire finite histories and time marginals under the resulting global probability law.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (populationDensity)

theorem Kyprianou.Ch10.Grey.canonical_tilted_population_law {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (T : Mechanism.Parameters) (hB : HasBranching Y) (hM : HasPathMarkov Y)
    (hT : HasIdentifiedMechanism Y T) (hk : T.killing = 0)
    (ρ : ℝ) (hρ : HasRightSlope (Mechanism.psi T) (ρ : EReal)) (hn : 0 ≤ ρ)
    (x : Time) (hx : 0 < x) :
    ∃ P : ProbabilityMeasure (Time → Mass),
      (P : Measure (Time → Mass)) {p | p 0 = (x : Mass)} = 1 ∧
      (∀ t : Time, (P : Measure (Time → Mass)).map (fun p => p t) =
        ((Y.law x).withDensity (populationDensity Y ρ x t)).map (Y.process t)) ∧
      ∀ t : Time, (P : Measure (Time → Mass)).map (fun p => fun s : Iic t => p s) =
        ((Y.law x).withDensity (populationDensity Y ρ x t)).map (fun w => fun s : Iic t => Y.process s.1 w) := by sorry

-- Prove2me | Theorems.hex_51.hex_9c.Thm_Kyprianou_Ch10_Grey_canonical_size_biased_cbi_law_from_actual_population
-- name    : Kyprianou.Ch10.Grey.canonical_size_biased_cbi_law_from_actual_population
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T07:59:15.871483+00:00
-- url     : https://prove2.me/theorems/519c2f08-597a-5dda-b10d-b281a8a588bb
-- title:
--   The original size-biased population histories admit a canonical CBI law
-- statement:
--   Construct a canonical family preserving each finite tilted path history for every positive start. The compact projective zero-start construction provides the full CBI Laplace law at zero as well, with the original branching mechanism and the exact immigration derivative gap.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (populationDensity sizeBiasedImmigration)

theorem Kyprianou.Ch10.Grey.canonical_size_biased_cbi_law_from_actual_population {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (T : Mechanism.Parameters) (hB : HasBranching Y) (hM : HasPathMarkov Y)
    (hT : HasIdentifiedMechanism Y T) (hk : T.killing = 0)
    (ρ : ℝ) (hρ : HasRightSlope (Mechanism.psi T) (ρ : EReal)) (hn : 0 ≤ ρ) :
    ∃ (I : Immigration.Parameters) (B : Immigration.CBIRaw (Time → Mass))
      (u : ℝ → Time → ℝ),
      Mechanism.HasCumulantODE u T ∧ B.state = (fun t p => p t) ∧
      (∀ θ : Time, Immigration.phi I θ = sizeBiasedImmigration T θ) ∧
      (∀ θ : Time, 0 < θ → Immigration.phi I θ =
        ENNReal.ofReal (deriv (fun r => Mechanism.psi T (Real.toNNReal r)) (θ : ℝ) - ρ)) ∧
      Immigration.HasCBILaplace B I (fun t θ => Real.toNNReal (u t θ)) ∧
      ∀ x t : Time, 0 < x →
        (B.original x).map (fun p => fun s : Iic t => p s) =
          ((Y.law x).withDensity (populationDensity Y ρ x t)).map (fun w => fun s : Iic t => Y.process s.1 w) := by sorry

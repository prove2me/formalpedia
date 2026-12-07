-- Prove2me | Theorems.hex_82.hex_b5.Thm_Kyprianou_Ch10_result_10_12_v2
-- name    : Kyprianou.Ch10.result_10_12_v2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T14:14:40.316493+00:00
-- url     : https://prove2.me/theorems/82b57164-4b49-5f98-9300-83f8f9c4548d
-- title:
--   The original branching population conditioned on survival, on canonical paths
-- statement:
--   The original-law scaled population is a martingale, and conditioning on distant survival converges on every finite-time event to its size-biased density. The compatible restrictions extend to a single probability law on reconstructed canonical population paths, which never hits zero. A canonical space is necessary because the original sample space need not contain surviving paths.
-- source:
--   Kyprianou (2006), Chapter 10, corrected specification.

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Mathlib.MeasureTheory.Measure.WithDensity

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (MechanismGrows GreyAtInfinity)
open Kyprianou.Ch10.StageDConditioning (populationDensity conditional extinction)

theorem Kyprianou.Ch10.result_10_12_v2 :
    ∀ (Ω : Type) (m : MeasurableSpace Ω), letI : MeasurableSpace Ω := m
    ∀ (Y : CSBPRaw Ω) (T : Mechanism.Parameters) (ρ : ℝ),
      HasBranching Y → HasPathMarkov Y → HasCadlagPaths Y →
      HasIdentifiedMechanism Y T → T.killing = 0 →
      HasRightSlope (Mechanism.psi T) (ρ : EReal) → 0 ≤ ρ →
      MechanismGrows T → GreyAtInfinity T →
      ∀ x : Time, 0 < x →
        ∃ (ν : Measure (Time → Mass)) (U : (Time → Mass) → Time → Mass)
          (F : Filtration Time m),
          IsProbabilityMeasure ν ∧ (∀ t : Time, Measurable (fun p => U p t)) ∧
          (∀ t : Time, ν.map (fun p => fun s : Iic t => U p s) =
            ((Y.law x).withDensity (populationDensity Y ρ x t)).map
              (fun w => fun s : Iic t => Y.process s.1 w)) ∧
          (∀ (t : Time) (A : Set Ω), MeasurableSet[naturalPast Y t] A →
            Tendsto (fun s : Time => conditional (Y.law x) A
              {w | (t : Mass)+(s : Mass) < extinction Y w}) atTop
              (nhds (((Y.law x).withDensity (populationDensity Y ρ x t)) A))) ∧
          (∀ᵐ p ∂ν, ∀ t : Time, U p t ≠ 0) ∧
          (∀ t : Time, F t = naturalPast Y t) ∧ OriginalLawMartingaleClause Y F ρ x  := by
  sorry

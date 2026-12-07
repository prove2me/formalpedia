-- Prove2me | Theorems.hex_91.hex_50.Thm_Kyprianou_Ch10_completeChapterTenCanonicalConditioningV1
-- name    : Kyprianou.Ch10.completeChapterTenCanonicalConditioningV1
-- status  : Open
-- author  : @WillR
-- created : 2026-12-06T17:47:33.52148+00:00
-- url     : https://prove2.me/theorems/91508dec-9081-5d1e-b7de-917161198350
-- title:
--   Kyprianou Chapter 10: all sixteen results with canonical conditioning
-- statement:
--   This conjunction preserves all sixteen milestone slots and uses the proved canonical finite-history version of Theorem 10.12.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Mathlib.MeasureTheory.Measure.WithDensity
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (MechanismGrows GreyAtInfinity)
open Kyprianou.Ch10.StageDConditioning (populationDensity conditional extinction)

theorem Kyprianou.Ch10.completeChapterTenCanonicalConditioningV1 :
    Kyprianou.Ch10.StageD1Certificates.certTheorem10_1 ∧
    Kyprianou.Ch10.StageD1Certificates.certTheorem10_2 ∧
    Kyprianou.Ch10.StageD1Certificates.certTheorem10_3 ∧
    Kyprianou.Ch10.StageD1Certificates.certTheorem10_5 ∧
    Kyprianou.Ch10.StageD1Certificates.certCorollary10_6 ∧
    Kyprianou.Ch10.StageD1Certificates.certTheorem10_7 ∧
    Kyprianou.Ch10.StageD1Certificates.certCorollary10_8 ∧
    Kyprianou.Ch10.StageD1Certificates.certCorollary10_9 ∧
    Kyprianou.Ch10.StageE1.theorem10_10_corrected_coupled_source_type ∧
    Kyprianou.Ch10.StageD1Certificates.certLemma10_11 ∧
    (∀ (Ω : Type) (m : MeasurableSpace Ω), letI : MeasurableSpace Ω := m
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
          (∀ t : Time, F t = naturalPast Y t) ∧ OriginalLawMartingaleClause Y F ρ x) ∧
    Kyprianou.Ch10.StageD1Certificates.certLemma10_13 ∧
    Kyprianou.Ch10.StageD1Certificates.certLemma10_14 ∧
    Kyprianou.Ch10.StageD1Certificates.certExercise10_1 ∧
    Kyprianou.Ch10.StageD1Certificates.certExercise10_2 ∧
    Kyprianou.Ch10.StageD1Certificates.certExercise10_3 := by
  sorry

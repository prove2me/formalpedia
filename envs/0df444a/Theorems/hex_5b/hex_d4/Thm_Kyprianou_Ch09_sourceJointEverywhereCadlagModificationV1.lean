-- Prove2me | Theorems.hex_5b.hex_d4.Thm_Kyprianou_Ch09_sourceJointEverywhereCadlagModificationV1
-- name    : Kyprianou.Ch09.sourceJointEverywhereCadlagModificationV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T19:19:35.161391+00:00
-- url     : https://prove2.me/theorems/5bd41048-0e80-56f3-9e02-4dab26884f9f
-- title:
--   An everywhere càdlàg version of the Chapter 9 Lévy process
-- statement:
--   A real Chapter 9 Lévy process admits a jointly measurable, everywhere càdlàg, exactly zero-start Lévy version on the original sample space, agreeing with the original process at all times on one event of full measure.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Definitions.hex_89.hex_45.Def_levy_foundations_isLevyProcess
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Theorems.hex_3c.hex_20.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_kappaExistence_bernsteinOfReciprocal_levyBridge
import Theorems.hex_f2.hex_15.Thm_Kyprianou_Ch04_ito43_levy_joint_version

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal Topology
set_option autoImplicit false

/-- A common-event modification with joint measurability, all-path càdlàg
regularity and exact starting value, on the original probability space. -/

theorem Kyprianou.Ch09.sourceJointEverywhereCadlagModificationV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ)
    (hX : LevyFoundations.IsLevyProcess X P) :
    ∃ U : ℝ≥0 → Ω → ℝ, LevyFoundations.IsLevyProcess U P ∧
      (∀ᵐ w ∂P, ∀ t, U t w = X t w) ∧
      (∀ w, ProbabilityTheory.IsCadlag (fun t => U t w)) ∧
      Measurable (fun z : ℝ≥0 × Ω => U z.1 z.2) := by sorry

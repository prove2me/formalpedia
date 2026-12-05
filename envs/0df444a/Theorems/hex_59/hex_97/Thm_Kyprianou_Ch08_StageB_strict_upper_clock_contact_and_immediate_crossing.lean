-- Prove2me | Theorems.hex_59.hex_97.Thm_Kyprianou_Ch08_StageB_strict_upper_clock_contact_and_immediate_crossing
-- name    : Kyprianou.Ch08.StageB.strict_upper_clock_contact_and_immediate_crossing
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:27:45.275734+00:00
-- url     : https://prove2.me/theorems/59974a01-8f73-509f-a276-d833b9a2efe6
-- title:
--   Positive strict-clock fixed points and diagonal record contacts
-- statement:
--   For a continuous real path starting at the origin, a positive fixed point of its strict level-passage clock is a diagonal record contact. At any diagonal record contact, strict upward crossing arbitrarily soon afterward gives the converse.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Definitions.hex_61.hex_69.Def_Kyprianou_Ch01_ExplicitLevyExamples
import Theorems.hex_8b.hex_03.Thm_Kyprianou_Ch01_firstUpperPassageContinuousContactAtFiniteTimeMcKean

set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped NNReal
open Kyprianou.Ch01 Kyprianou.Ch08

/-- A positive fixed point of the strict upper clock is a diagonal record
contact. Conversely, at such a contact, immediate strict upward crossing
forces the strict clock to take exactly the contact time. -/

theorem Kyprianou.Ch08.StageB.strict_upper_clock_contact_and_immediate_crossing {Ω : Type} [MeasurableSpace Ω]
    (B : ℝ≥0 → Ω → ℝ) (w : Ω)
    (hB : Continuous (fun t => B t w)) (h0 : B 0 w = 0)
    (t : ℝ≥0) (ht : 0 < t) :
    let H := firstUpperPassage B (t : ℝ) w
    (H = (t : WithTop ℝ≥0) →
      B t w = runningSup B t w ∧ B t w = (t : ℝ)) ∧
    (B t w = runningSup B t w → B t w = (t : ℝ) →
      (∀ ε : ℝ≥0, 0 < ε → ∃ u : ℝ≥0, 0 < u ∧ u < ε ∧ B (t + u) w > B t w) →
      H = (t : WithTop ℝ≥0)) := by sorry

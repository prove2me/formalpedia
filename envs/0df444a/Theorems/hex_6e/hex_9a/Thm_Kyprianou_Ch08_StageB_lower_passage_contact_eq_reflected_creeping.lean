-- Prove2me | Theorems.hex_6e.hex_9a.Thm_Kyprianou_Ch08_StageB_lower_passage_contact_eq_reflected_creeping
-- name    : Kyprianou.Ch08.StageB.lower_passage_contact_eq_reflected_creeping
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T11:39:42.834812+00:00
-- url     : https://prove2.me/theorems/6e9a57bf-36e4-5ec9-9413-68a60bb76f1b
-- title:
--   Lower contact equals upper creeping for a reflected path version
-- statement:
--   Suppose two versions of a real process agree at every time outside one null set. At any real level a, contact in finite first strict lower passage of the original process through −a has the same probability as upper creeping of the reflected version at a, with no killing.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch08 Kyprianou.Ch05

/-- A lower contact event and upper creeping for the reflected measurable
version agree at every level, without any rescaling. -/

theorem Kyprianou.Ch08.StageB.lower_passage_contact_eq_reflected_creeping {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X Y : ℝ≥0 → Ω → ℝ) (hp : ∀ᵐ ω ∂P, ∀ t, Y t ω = X t ω)
    (a : ℝ) :
    (P {ω | postPassageValue X (tauMinus X (-a) ω) ω = some (-a)}).toReal =
      creepingProbability P (fun t ω => -Y t ω)
        (fun _ => (⊤ : WithTop ℝ≥0)) a := by sorry

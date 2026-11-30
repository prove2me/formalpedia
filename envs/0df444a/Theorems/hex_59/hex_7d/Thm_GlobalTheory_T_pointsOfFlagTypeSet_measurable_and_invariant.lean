-- Prove2me | Theorems.hex_59.hex_7d.Thm_GlobalTheory_T_pointsOfFlagTypeSet_measurable_and_invariant
-- name    : GlobalTheory.T.pointsOfFlagTypeSet_measurable_and_invariant
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:13:35.927133+00:00
-- url     : https://prove2.me/theorems/597da68b-e892-5f91-b69f-7d93fbebb530
-- title:
--   T: points Of Flag Type Set measurable and invariant
-- statement:
--   The T construction uses the points Of Flag Type Set measurable and invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PointsOfFlagTypeSetMeasurableAndInvariantStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PointsOfFlagTypeSetMeasurableAndInvariantStatement.lean#L6-L7

import Mathlib
import Definitions.hex_b2.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PointsOfFlagTypeSetMeasurableAndInvariant
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_ba.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PointsOfFlagTypeSetMeasurableAndInvariantStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.pointsOfFlagTypeSet_measurable_and_invariant : ∀ (I : AutInst) (a : ℕ) (j : Fin a → ℕ) (B : Set (Fin a → ℝ)), MeasurableSet B → MeasurableSet (typeSet I j B) ∧ (∀ γ ∈ I.GFset, ∀ x ∈ typeSet I j B, γ * x ∈ typeSet I j B) ∧ ∀ x ∈ typeSet I j B, ∀ k ∈ I.Kset, (x.1, x.2 * k) ∈ typeSet I j B := by sorry

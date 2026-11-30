-- Prove2me | Theorems.hex_bd.hex_34.Thm_GlobalTheory_T_flat_form_smooth_on_cover
-- name    : GlobalTheory.T.flat_form_smooth_on_cover
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:21:38.311944+00:00
-- url     : https://prove2.me/theorems/bd341a7b-09a0-40cd-9ca2-4157d921bddc
-- title:
--   T: flat form smooth on cover
-- statement:
--   The T construction uses the flat form smooth on cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatFormSmoothOnCoverStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatFormSmoothOnCoverStatement.lean#L8-L9

import Mathlib
import Definitions.hex_c5.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormSmoothOnCover
import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_28.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormSmoothOnCoverStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.flat_form_smooth_on_cover : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}, IsPeriodMap B τ → ContDiffOn ℝ ∞ (om0 τ) (cov B g) := by sorry

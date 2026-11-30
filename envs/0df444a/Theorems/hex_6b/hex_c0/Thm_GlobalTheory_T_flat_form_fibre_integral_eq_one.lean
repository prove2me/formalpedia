-- Prove2me | Theorems.hex_6b.hex_c0.Thm_GlobalTheory_T_flat_form_fibre_integral_eq_one
-- name    : GlobalTheory.T.flat_form_fibre_integral_eq_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:26:28.55739+00:00
-- url     : https://prove2.me/theorems/6bc034d6-ef92-5576-99a4-f523e32c3d50
-- title:
--   T: flat form fibre integral eq one
-- statement:
--   The T construction uses the flat form fibre integral eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatFormFibreIntegralEqOneStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatFormFibreIntegralEqOneStatement.lean#L8-L9

import Mathlib
import Definitions.hex_18.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormFibreIntegralEqOne
import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_8b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormFibreIntegralEqOneStatement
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

theorem GlobalTheory.T.flat_form_fibre_integral_eq_one : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}, IsPeriodMap B τ → ∀ b ∈ B, fibreInt τ (om0 τ) b = 1 := by sorry

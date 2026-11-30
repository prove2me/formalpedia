-- Prove2me | Theorems.hex_b0.hex_79.Thm_GlobalTheory_T_quadratic_form_fderiv_complex
-- name    : GlobalTheory.T.quadratic_form_fderiv_complex
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T13:18:58.88463+00:00
-- url     : https://prove2.me/theorems/b0793964-744d-535d-ae51-8c3263a3061e
-- title:
--   T: quadratic form fderiv complex
-- statement:
--   The T construction uses the quadratic form fderiv complex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuadraticFormFderivComplexStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuadraticFormFderivComplexStatement.lean#L8-L9

import Mathlib
import Definitions.hex_19.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuadraticFormFderivComplex
import Mathlib
import Definitions.hex_fd.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReQuad
import Definitions.hex_40.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuadraticFormFderivComplexStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.ThetaMet
open scoped Real ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.quadratic_form_fderiv_complex : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}, IsPeriodMap B τ → ∀ P ∈ cov B g, ∀ v : Pt E g, fderiv ℝ (quad τ) P (Complex.I • v) = fderiv ℝ (reQuad τ) P v + 2 * ∑ i, flat τ P (Sum.inl i) * dflat τ P v (Sum.inr i) := by sorry

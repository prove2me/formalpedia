-- Prove2me | Theorems.hex_b1.hex_df.Thm_GlobalTheory_T_hermitian_form_const_mul_inner
-- name    : GlobalTheory.T.hermitian_form_const_mul_inner
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T12:33:19.720676+00:00
-- url     : https://prove2.me/theorems/b1df7205-aa91-41cd-b406-a2e57ce3d14a
-- title:
--   T: hermitian form const mul inner
-- statement:
--   The T construction uses the hermitian form const mul inner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianFormConstMulInnerStatement.lean#L8-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianFormConstMulInnerStatement.lean#L8-L12

import Mathlib
import Definitions.hex_cb.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFormConstMulInner
import Mathlib
import Definitions.hex_7a.hex_e6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RealMetaplecticRepresentation
import Definitions.hex_51.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFormConstMulInnerStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.RealWeil
open scoped SchwartzMap
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hermitian_form_const_mul_inner : ∀ (n : ℕ) (B : Sch (Fin n) → Sch (Fin n) → ℂ), (∀ h h', B h' h = starRingEnd ℂ (B h h')) →
    (∀ h, 0 ≤ (B h h).re) →
    (∀ f f' g g' : Sch (Fin n), (∫ x, f x * starRingEnd ℂ (g x)) * B g' f' = (∫ x, g' x * starRingEnd ℂ (f' x)) * B f g) →
    ∃ c : ℝ, 0 ≤ c ∧ ∀ h h', B h h' = c * ∫ x, h x * starRingEnd ℂ (h' x) := by sorry

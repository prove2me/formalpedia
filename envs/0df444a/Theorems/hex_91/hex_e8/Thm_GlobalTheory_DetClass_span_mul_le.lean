-- Prove2me | Theorems.hex_91.hex_e8.Thm_GlobalTheory_DetClass_span_mul_le
-- name    : GlobalTheory.DetClass.span_mul_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T12:43:25.984332+00:00
-- url     : https://prove2.me/theorems/91e81058-1f0b-4c8f-acd7-bdc6861291e0
-- title:
--   Det Class: span mul le
-- statement:
--   The Det Class construction uses the span mul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProdClassGroupMk0EqOfLinearEquivPi.lean#L44-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProdClassGroupMk0EqOfLinearEquivPi.lean#L44-L66

import Mathlib
import Definitions.hex_57.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdClassGroupMk0EqOfLinearEquivPi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.DetClass
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]
open Pointwise

theorem GlobalTheory.DetClass.span_mul_le {I J : ι → Ideal R} (φ : ((i : ι) → I i) →ₗ[R] ((i : ι) → J i))
    (b : (i : ι) → I i) :
    Ideal.span {(mat φ b).det} * ∏ i, I i ≤ Ideal.span {∏ i, (b i : R)} * ∏ j, J j := by sorry

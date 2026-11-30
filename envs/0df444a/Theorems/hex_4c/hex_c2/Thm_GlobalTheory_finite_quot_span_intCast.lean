-- Prove2me | Theorems.hex_4c.hex_c2.Thm_GlobalTheory_finite_quot_span_intCast
-- name    : GlobalTheory.finite_quot_span_intCast
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:28:24.922355+00:00
-- url     : https://prove2.me/theorems/4cc2dfe5-5227-46ec-9b4b-e478fb734e1b
-- title:
--   Global Theory: finite quot span int Cast
-- statement:
--   The Global Theory construction uses the finite quot span int Cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClassGroupTorsionPrincipalPower.lean#L7-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClassGroupTorsionPrincipalPower.lean#L7-L20

import Mathlib
import Definitions.hex_19.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassGroupTorsionPrincipalPower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Submodule

theorem GlobalTheory.finite_quot_span_intCast (A : Type) [CommRing A] [Module.Finite ℤ A] (M : ℤ) (hM : M ≠ 0) :
    Finite (A ⧸ Ideal.span {(M : A)}) := by sorry

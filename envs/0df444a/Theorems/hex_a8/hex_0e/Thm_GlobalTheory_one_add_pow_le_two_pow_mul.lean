-- Prove2me | Theorems.hex_a8.hex_0e.Thm_GlobalTheory_one_add_pow_le_two_pow_mul
-- name    : GlobalTheory.one_add_pow_le_two_pow_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-24T23:13:25.679366+00:00
-- url     : https://prove2.me/theorems/a80eb819-da43-48cc-91c5-9e2285443a3b
-- title:
--   Global Theory: one add pow le two pow mul
-- statement:
--   The Global Theory construction uses the one add pow le two pow mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixCoeffDecayFirstPart.lean#L8-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixCoeffDecayFirstPart.lean#L8-L19

import Mathlib
import Definitions.hex_7a.hex_e6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RealMetaplecticRepresentation
import Definitions.hex_31.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixCoeffDecayFirstPart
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
open GlobalTheory

theorem GlobalTheory.one_add_pow_le_two_pow_mul (a : ℝ) (ha : 0 ≤ a) (N : ℕ) :
    (1 + a) ^ N ≤ 2 ^ N * (1 + a ^ N) := by sorry

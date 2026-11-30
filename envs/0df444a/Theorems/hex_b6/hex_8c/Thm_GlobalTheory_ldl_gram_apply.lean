-- Prove2me | Theorems.hex_b6.hex_8c.Thm_GlobalTheory_ldl_gram_apply
-- name    : GlobalTheory.ldl_gram_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:32:28.272836+00:00
-- url     : https://prove2.me/theorems/b68cdb4c-3f9f-5ef6-99ee-2bd39819212a
-- title:
--   Global Theory: ldl gram apply
-- statement:
--   The Global Theory construction uses the ldl gram apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UpperTriangularNearUnitDiagonalOfTwistedGramNear.lean#L6-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UpperTriangularNearUnitDiagonalOfTwistedGramNear.lean#L6-L10

import Mathlib
import Definitions.hex_2a.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UpperTriangularNearUnitDiagonalOfTwistedGramNear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open GlobalTheory

theorem GlobalTheory.ldl_gram_apply {r : ℕ} (ε : Fin r → ℝ) (b : Matrix (Fin r) (Fin r) ℂ) (a c : Fin r) :
    (bᵀ * Matrix.diagonal (fun a => ((ε a : ℝ) : ℂ)) * b.map (starRingEnd ℂ)) a c
      = ∑ j, b j a * ((ε j : ℝ) : ℂ) * starRingEnd ℂ (b j c) := by sorry

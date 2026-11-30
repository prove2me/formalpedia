-- Prove2me | Theorems.hex_5c.hex_36.Thm_GlobalTheory_imForm_apply
-- name    : GlobalTheory.imForm_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:28:25.348861+00:00
-- url     : https://prove2.me/theorems/5c3639d1-d7a1-4bee-93cc-9a82ec7d5509
-- title:
--   Global Theory: im Form apply
-- statement:
--   The Global Theory construction uses the im Form apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffAtGramOfImFormConst.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffAtGramOfImFormConst.lean#L21-L22

import Mathlib
import Definitions.hex_72.hex_76.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LeTwoMulOfForallScale
import Definitions.hex_92.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffAtGramOfImFormConst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open scoped ContDiff
noncomputable section
open GlobalTheory

theorem GlobalTheory.imForm_apply {g : ℕ} (H : Matrix (Fin g) (Fin g) ℂ) (v w : Fin g → ℂ) :
    imForm H v w = (HermFrame.form H v w).im := by sorry

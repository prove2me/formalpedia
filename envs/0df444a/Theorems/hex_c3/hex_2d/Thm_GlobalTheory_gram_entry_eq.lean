-- Prove2me | Theorems.hex_c3.hex_2d.Thm_GlobalTheory_gram_entry_eq
-- name    : GlobalTheory.gram_entry_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:28:41.760608+00:00
-- url     : https://prove2.me/theorems/c32dafa9-3a13-546a-bfe4-2cf4561a90f2
-- title:
--   Global Theory: gram entry eq
-- statement:
--   The Global Theory construction uses the gram entry eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffAtGramOfImFormConst.lean#L35-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffAtGramOfImFormConst.lean#L35-L39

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

theorem GlobalTheory.gram_entry_eq {g : ℕ} (H : Matrix (Fin g) (Fin g) ℂ) (i i' : Fin g) :
    H i i' = ((imForm H (Complex.I • Pi.single i 1) (Pi.single i' 1) : ℝ) : ℂ)
      + Complex.I * ((imForm H (Pi.single i 1) (Pi.single i' 1) : ℝ) : ℂ) := by sorry

-- Prove2me | Theorems.hex_53.hex_7c.Thm_GlobalTheory_GradedGramRe_gradedGram_re_eq_grSq
-- name    : GlobalTheory.GradedGramRe.gradedGram_re_eq_grSq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T21:31:56.176049+00:00
-- url     : https://prove2.me/theorems/537c4e8b-f25e-5622-bc17-3b622178e552
-- title:
--   Graded Gram Re: graded Gram re eq gr Sq
-- statement:
--   The Graded Gram Re construction uses the graded Gram re eq gr Sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GradedGramReEqSq.lean#L10-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GradedGramReEqSq.lean#L10-L19

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_8c.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelHodgeGram
import Definitions.hex_8a.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedGramReEqSq
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexOrder
open GlobalTheory.HodgeLocGeo
open GlobalTheory GlobalTheory.GradedGramRe

theorem GlobalTheory.GradedGramRe.gradedGram_re_eq_grSq : ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ), M.PosDef → ∀ i : Fin n,
    (GlobalTheory.HermFrame.gradedGram M i () ()).re = GlobalTheory.GradedNorm.grSq M i := by sorry

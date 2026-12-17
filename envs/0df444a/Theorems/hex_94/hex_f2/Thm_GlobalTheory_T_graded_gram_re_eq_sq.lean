-- Prove2me | Theorems.hex_94.hex_f2.Thm_GlobalTheory_T_graded_gram_re_eq_sq
-- name    : GlobalTheory.T.graded_gram_re_eq_sq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:45:29.208122+00:00
-- url     : https://prove2.me/theorems/94f2e0a3-ba68-543d-b830-74a73549cf7a
-- title:
--   T: graded gram re eq sq
-- statement:
--   The T construction uses the graded gram re eq sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GradedGramReEqSqStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GradedGramReEqSqStatement.lean#L11-L12

import Mathlib
import Definitions.hex_8a.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedGramReEqSq
import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_8c.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelHodgeGram
import Definitions.hex_85.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedGramReEqSqStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.graded_gram_re_eq_sq : ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ), M.PosDef → ∀ i : Fin n, (GlobalTheory.HermFrame.gradedGram M i () ()).re = GlobalTheory.GradedNorm.grSq M i := by sorry

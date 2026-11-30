-- Prove2me | Theorems.hex_50.hex_bc.Thm_GlobalTheory_FinGL_PosOne_edgeSum_one
-- name    : GlobalTheory.FinGL.PosOne.edgeSum_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:14:00.588421+00:00
-- url     : https://prove2.me/theorems/50bccb72-5a08-5ac0-9c62-59e4b4e0cb5f
-- title:
--   Pos One: edge Sum one
-- statement:
--   The Pos One construction uses the edge Sum one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymmetricPositionCharMultiplicityEqSumDegenerate.lean#L288-L294
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymmetricPositionCharMultiplicityEqSumDegenerate.lean#L288-L294

import Mathlib
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_9b.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankMirabolicWhittakerEigenspaceStatement
import Definitions.hex_d8.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricPositionCharMultiplicityEqSumDegenerate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.PosOne
open GlobalTheory.FinGL Formalism.L2.DIV Module Matrix
variable {F : Type} [Field F] {r : ℕ}

theorem GlobalTheory.FinGL.PosOne.edgeSum_one {n : ℕ} (E : Fin n → Fin n → Prop) [DecidableRel E] (h : ∀ a b, E a b → b.val = a.val + 1) :
    edgeSum E (1 : GL (Fin n) F) = 0 := by sorry

-- Prove2me | Theorems.hex_87.hex_ab.Thm_GlobalTheory_FinGL_PosOne_mem_unipSym_iff
-- name    : GlobalTheory.FinGL.PosOne.mem_unipSym_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:13:49.901766+00:00
-- url     : https://prove2.me/theorems/87ab24ba-2aa3-5593-a2cb-8c38267e1828
-- title:
--   Pos One: mem unip Sym iff
-- statement:
--   The Pos One construction uses the mem unip Sym iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymmetricPositionCharMultiplicityEqSumDegenerate.lean#L278-L286
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymmetricPositionCharMultiplicityEqSumDegenerate.lean#L278-L286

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

theorem GlobalTheory.FinGL.PosOne.mem_unipSym_iff {k : ℕ} (h : k + 1 ≤ r) (g : GL (Fin r) F) : g ∈ unipSym F r 0 k ↔
    ∃ hg : g ∈ tailUnip F r k, (corner h ⟨g, hg⟩ : GL (Fin (k + 1)) F) ∈ unipSym F (k + 1) 0 k := by sorry

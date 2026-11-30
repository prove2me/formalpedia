-- Prove2me | Theorems.hex_ce.hex_d6.Thm_GlobalTheory_CholFrame_gradedGram_chol
-- name    : GlobalTheory.CholFrame.gradedGram_chol
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:00:15.676299+00:00
-- url     : https://prove2.me/theorems/ced6d44c-7d23-5d1a-9cd1-44121d256591
-- title:
--   Chol Frame: graded Gram chol
-- statement:
--   The Chol Frame construction uses the graded Gram chol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineGramCurvatureFormula.lean#L102-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineGramCurvatureFormula.lean#L102-L115

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_88.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineGramCurvatureFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex ComplexConjugate Filter Topology GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CholFrame

theorem GlobalTheory.CholFrame.gradedGram_chol {N : ℕ} (S : Matrix (Fin N) (Fin N) ℂ) (hS : S.BlockTriangular id)
    (hd : ∀ j, S j j ≠ 0) (i : Fin N) :
    gradedGram (Sᵀ * Sᴴᵀ) i () () = S i i * conj (S i i) := by sorry

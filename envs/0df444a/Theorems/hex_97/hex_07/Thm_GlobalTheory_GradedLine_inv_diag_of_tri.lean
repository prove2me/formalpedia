-- Prove2me | Theorems.hex_97.hex_07.Thm_GlobalTheory_GradedLine_inv_diag_of_tri
-- name    : GlobalTheory.GradedLine.inv_diag_of_tri
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:00:49.465344+00:00
-- url     : https://prove2.me/theorems/9707f269-a158-5e52-9e17-20db7b196739
-- title:
--   Graded Line: inv diag of tri
-- statement:
--   The Graded Line construction uses the inv diag of tri property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineGramCurvatureFormula.lean#L210-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineGramCurvatureFormula.lean#L210-L216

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
open GlobalTheory GlobalTheory.GradedLine
open GlobalTheory.CholFrame

theorem GlobalTheory.GradedLine.inv_diag_of_tri {n : ℕ} {S : Matrix (Fin n) (Fin n) ℂ} (hS : S.BlockTriangular id)
    (hu : IsUnit S.det) (i : Fin n) : S⁻¹ i i = (S i i)⁻¹ := by sorry

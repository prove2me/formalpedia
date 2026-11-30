-- Prove2me | Theorems.hex_9f.hex_a9.Thm_GlobalTheory_GradedLine_sum_eq_sum_Ioi_add
-- name    : GlobalTheory.GradedLine.sum_eq_sum_Ioi_add
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:00:49.158635+00:00
-- url     : https://prove2.me/theorems/9fa9638c-05f3-5948-8fb1-7d5f8aa71998
-- title:
--   Graded Line: sum eq sum Ioi add
-- statement:
--   The Graded Line construction uses the sum eq sum Ioi add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineGramCurvatureFormula.lean#L218-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineGramCurvatureFormula.lean#L218-L224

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

theorem GlobalTheory.GradedLine.sum_eq_sum_Ioi_add {n : ℕ} (f : Fin n → ℂ) (i : Fin n) (hf : ∀ l, l < i → f l = 0) :
    ∑ l, f l = ∑ l ∈ Finset.Ioi i, f l + f i := by sorry

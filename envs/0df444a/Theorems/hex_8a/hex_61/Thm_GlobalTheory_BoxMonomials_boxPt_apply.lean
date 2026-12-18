-- Prove2me | Theorems.hex_8a.hex_61.Thm_GlobalTheory_BoxMonomials_boxPt_apply
-- name    : GlobalTheory.BoxMonomials.boxPt_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T00:04:44.236214+00:00
-- url     : https://prove2.me/theorems/8a616eb3-891b-57a2-82ed-3239e4b49b68
-- title:
--   Box Monomials: box Pt apply
-- statement:
--   The Box Monomials construction uses the box Pt apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffEqZeroOfEvAEqZeroOfLeFinrank.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffEqZeroOfEvAEqZeroOfLeFinrank.lean#L15-L16

import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_bc.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerSeriesEvalAtNilpotentXEqCoordinateStatement
import Definitions.hex_33.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffEqZeroOfEvAEqZeroOfLeFinrank
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
open GlobalTheory GlobalTheory.BoxMonomials
variable {d : ℕ}

theorem GlobalTheory.BoxMonomials.boxPt_apply {q : ℕ} (a : Fin d → Fin q) (i : Fin d) : boxPt a i = a i := by sorry

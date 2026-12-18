-- Prove2me | Theorems.hex_86.hex_58.Thm_GlobalTheory_BoxMonomials_boxPt_injective
-- name    : GlobalTheory.BoxMonomials.boxPt_injective
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T00:04:46.374526+00:00
-- url     : https://prove2.me/theorems/8658edbd-b04f-55a5-ac03-96369fea5326
-- title:
--   Box Monomials: box Pt injective
-- statement:
--   The Box Monomials construction uses the box Pt injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffEqZeroOfEvAEqZeroOfLeFinrank.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffEqZeroOfEvAEqZeroOfLeFinrank.lean#L18-L21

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

theorem GlobalTheory.BoxMonomials.boxPt_injective {q : ℕ} : Function.Injective (boxPt (d := d) (q := q)) := by sorry

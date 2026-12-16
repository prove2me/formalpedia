-- Prove2me | Theorems.hex_d8.hex_84.Thm_GlobalTheory_T_normalized_part_of_class_sum
-- name    : GlobalTheory.T.normalized_part_of_class_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T15:01:00.823809+00:00
-- url     : https://prove2.me/theorems/d88479d7-038f-59d3-a5f4-16da5a520442
-- title:
--   T: normalized part of class sum
-- statement:
--   The T construction uses the normalized part of class sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormalizedPartOfClassSumStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormalizedPartOfClassSumStatement.lean#L8-L9

import Mathlib
import Definitions.hex_02.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalizedPartOfClassSum
import Definitions.hex_1c.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RowSideOfCompatibleThetaPair
import Definitions.hex_22.hex_78.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ClassSumPin
import Definitions.hex_21.hex_f1.Def_Formalism_LocalRingCardinality_DataNChTie
import Definitions.hex_e3.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalizedPartOfClassSumStatement
import Theorems.hex_fe.hex_f3.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_pt
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Fc GlobalTheory.Fc.Ind GlobalTheory.BigTop
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.normalized_part_of_class_sum : ∀ (D : D7) (O : Obj D) (c : ℝ) (b : Part D O c), PDiv D O c b → GlobalTheory.ExportPin.ClassSumPin b.pt → PNmj D O c b := by sorry

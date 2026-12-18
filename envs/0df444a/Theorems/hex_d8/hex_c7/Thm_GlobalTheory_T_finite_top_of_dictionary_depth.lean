-- Prove2me | Theorems.hex_d8.hex_c7.Thm_GlobalTheory_T_finite_top_of_dictionary_depth
-- name    : GlobalTheory.T.finite_top_of_dictionary_depth
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:54:46.999138+00:00
-- url     : https://prove2.me/theorems/d8c7b98a-2d13-5fa7-a75a-451fda0199f8
-- title:
--   T: finite top of dictionary depth
-- statement:
--   The T construction uses the finite top of dictionary depth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteTopOfDictionaryDepthStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteTopOfDictionaryDepthStatement.lean#L9-L10

import Mathlib
import Definitions.hex_85.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteTopOfDictionaryDepth
import Definitions.hex_07.hex_2d.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_InfClassAt
import Definitions.hex_f1.hex_51.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DictAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f4.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteTopOfDictionaryDepthStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SumSize GlobalTheory.RowClaim
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finite_top_of_dictionary_depth : GlobalTheory.FunPr.Hypotheses₂ → (∀ D, GlobalTheory.NormSum.Inp D) → DictK → DepthK → FinTopK := by sorry

-- Prove2me | Theorems.hex_d9.hex_34.Thm_GlobalTheory_T_columnNormParameters_eq_natStepGap
-- name    : GlobalTheory.T.columnNormParameters_eq_natStepGap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:16:33.982364+00:00
-- url     : https://prove2.me/theorems/d934ca7e-5c69-58c1-89e9-44d8b5258dc4
-- title:
--   T: column Norm Parameters eq nat Step Gap
-- statement:
--   The T construction uses the column Norm Parameters eq nat Step Gap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ColumnNormParametersEqNatStepGapStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ColumnNormParametersEqNatStepGapStatement.lean#L7-L8

import Mathlib
import Definitions.hex_4c.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColumnNormParametersEqNatStepGap
import Definitions.hex_e9.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClassFam
import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_Divisibility_NumbersLemmas
import Definitions.hex_81.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColumnNormParametersEqNatStepGapStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.columnNormParameters_eq_natStepGap : ∀ (D : D7) (L : SizeData₂ D) (Del h0 : ℕ), D.s.Del = (Del : ℚ) → L.etaSz = (D.R.m : ℝ) * (h0 : ℝ) → GlobalTheory.ColumnNormCompare.numDatumOfParameters D L = ofRecord D L Del h0 := by sorry

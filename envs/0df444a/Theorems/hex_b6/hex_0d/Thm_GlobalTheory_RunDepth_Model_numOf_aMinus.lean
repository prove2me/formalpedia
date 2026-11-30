-- Prove2me | Theorems.hex_b6.hex_0d.Thm_GlobalTheory_RunDepth_Model_numOf_aMinus
-- name    : GlobalTheory.RunDepth.Model.numOf_aMinus
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:59:00.423749+00:00
-- url     : https://prove2.me/theorems/b60d0e55-2a0b-5d7d-9163-6078c7779918
-- title:
--   Model: num Of a Minus
-- statement:
--   The Model construction uses the num Of a Minus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Jets/NotRunTiesZeroSteps.lean#L142-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Jets/NotRunTiesZeroSteps.lean#L142-L143

import Mathlib
import Definitions.hex_83.hex_42.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmQuadraticFormEqAlternatingForm
import Definitions.hex_f9.hex_69.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GaugeUniqC
import Definitions.hex_5e.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Jets_NotRunTiesZeroSteps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RunDepth GlobalTheory.RunDepth.Model
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.DIV Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree
variable {D : D7} {L : SizeData₂ D} {Pm : ParameterChoice' D L}

theorem GlobalTheory.RunDepth.Model.numOf_aMinus (L : SizeData₂ D) (j : ℕ) (z : RPl D.R) (i : ℕ) :
    (numOf D L).aMinus j z i = DV.aMinusQ D j (plOf D z) i := by sorry

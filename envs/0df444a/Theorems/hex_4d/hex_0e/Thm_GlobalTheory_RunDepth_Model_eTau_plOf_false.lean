-- Prove2me | Theorems.hex_4d.hex_0e.Thm_GlobalTheory_RunDepth_Model_eTau_plOf_false
-- name    : GlobalTheory.RunDepth.Model.eTau_plOf_false
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:58:08.454749+00:00
-- url     : https://prove2.me/theorems/4d0efa3f-d2ed-532a-9678-5353a910ecf8
-- title:
--   Model: e Tau pl Of false
-- statement:
--   The Model construction uses the e Tau pl Of false property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Jets/NotRunTiesZeroSteps.lean#L145-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Jets/NotRunTiesZeroSteps.lean#L145-L147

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

theorem GlobalTheory.RunDepth.Model.eTau_plOf_false (t : D.R.A) :
    (D.eTau (plOf D (false, t)) : D.R.GG) = D.R.tau1 t := by sorry

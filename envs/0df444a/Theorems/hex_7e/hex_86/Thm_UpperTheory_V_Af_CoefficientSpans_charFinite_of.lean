-- Prove2me | Theorems.hex_7e.hex_86.Thm_UpperTheory_V_Af_CoefficientSpans_charFinite_of
-- name    : UpperTheory.V.Af.CoefficientSpans.charFinite_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T22:02:59.421584+00:00
-- url     : https://prove2.me/theorems/7e868cd7-7465-5dba-8e85-a8abdcd27b4b
-- title:
--   Coefficient Spans: char Finite of
-- statement:
--   The Coefficient Spans construction uses the char Finite of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/CoefficientSpans/FiniteCoeffSpan.lean#L52-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/CoefficientSpans/FiniteCoeffSpan.lean#L52-L68

import Definitions.hex_a3.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsSpanFormsNeBot_6dc011777b75f87a
import Definitions.hex_f2.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_InfEmbGrpEq
import Definitions.hex_ba.hex_24.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_FormsFiniteness_FormsFiniteAlt
import Definitions.hex_ea.hex_2c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CoefficientSpans_FiniteCoeffSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open UpperTheory UpperTheory.V UpperTheory.V.Af UpperTheory.V.Af.CoefficientSpans

theorem UpperTheory.V.Af.CoefficientSpans.charFinite_of (h : Fin.FormsFinite) : CharFinite := by sorry

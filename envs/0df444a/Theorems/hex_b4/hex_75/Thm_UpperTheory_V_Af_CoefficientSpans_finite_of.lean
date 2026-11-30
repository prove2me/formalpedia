-- Prove2me | Theorems.hex_b4.hex_75.Thm_UpperTheory_V_Af_CoefficientSpans_finite_of
-- name    : UpperTheory.V.Af.CoefficientSpans.finite_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T22:03:01.924983+00:00
-- url     : https://prove2.me/theorems/b475daa5-2f26-5c97-a51e-26453b50576f
-- title:
--   Coefficient Spans: finite of
-- statement:
--   The Coefficient Spans construction uses the finite of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/CoefficientSpans/FiniteCoeffSpan.lean#L70-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/CoefficientSpans/FiniteCoeffSpan.lean#L70-L113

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

theorem UpperTheory.V.Af.CoefficientSpans.finite_of (h0 : CharFinite) (h1 : AutTo) (h2 : CptTo) (h3 : CentreTo) :
    GlobalTheory.Published.AutomorphicFormsFiniteGL := by sorry

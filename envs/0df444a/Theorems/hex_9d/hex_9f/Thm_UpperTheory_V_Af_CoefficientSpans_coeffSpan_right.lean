-- Prove2me | Theorems.hex_9d.hex_9f.Thm_UpperTheory_V_Af_CoefficientSpans_coeffSpan_right
-- name    : UpperTheory.V.Af.CoefficientSpans.coeffSpan_right
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T22:02:52.012495+00:00
-- url     : https://prove2.me/theorems/9d9f5835-f54b-5bfe-a16e-4ff8ac17d78c
-- title:
--   Coefficient Spans: coeff Span right
-- statement:
--   The Coefficient Spans construction uses the coeff Span right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/CoefficientSpans/FiniteCoeffSpan.lean#L43-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/CoefficientSpans/FiniteCoeffSpan.lean#L43-L50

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

theorem UpperTheory.V.Af.CoefficientSpans.coeffSpan_right {G W : Type} [Group G] [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ G W) :
    ∀ f ∈ GlobalTheory.Published.AutFin.coeffSpan ρ, ∀ k' : G, (fun k => f (k * k')) ∈ GlobalTheory.Published.AutFin.coeffSpan ρ := by sorry

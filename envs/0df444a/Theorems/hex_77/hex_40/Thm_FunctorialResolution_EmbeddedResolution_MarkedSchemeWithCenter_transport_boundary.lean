-- Prove2me | Theorems.hex_77.hex_40.Thm_FunctorialResolution_EmbeddedResolution_MarkedSchemeWithCenter_transport_boundary
-- name    : FunctorialResolution.EmbeddedResolution.MarkedSchemeWithCenter.transport_boundary
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T14:26:59.031932+00:00
-- url     : https://prove2.me/theorems/7740a1b5-8b49-55ca-b2f7-8f1bdd4b328e
-- title:
--   Marked Scheme With Center: transport boundary
-- statement:
--   The Marked Scheme With Center construction uses the transport boundary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/IdealPrincipalization/MarkedOrderReduction/MarkedSchemeWithCenter.lean#L47-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/IdealPrincipalization/MarkedOrderReduction/MarkedSchemeWithCenter.lean#L47-L48

import Mathlib
import Definitions.hex_d8.hex_82.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_BlowupSequenceData
import Definitions.hex_c0.hex_78.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_Append
import Definitions.hex_cb.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequence
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_84.hex_51.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedOrderReduction_MarkedSchemeWithCenter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution
open FunctorialResolution.EmbeddedResolution.MarkedSchemeWithCenter
variable {k : Type u} [Field k]

theorem FunctorialResolution.EmbeddedResolution.MarkedSchemeWithCenter.transport_boundary (D : MarkedSchemeWithCenter k) {A : Scheme.{u}} (e : A ≅ D.ambient) :
    (D.transport e).boundary = D.boundary.map (fun J => J.comap e.hom) := by sorry

attribute [defeq] FunctorialResolution.EmbeddedResolution.MarkedSchemeWithCenter.transport_boundary

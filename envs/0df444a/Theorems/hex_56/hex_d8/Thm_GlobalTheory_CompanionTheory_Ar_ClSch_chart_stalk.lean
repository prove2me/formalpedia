-- Prove2me | Theorems.hex_56.hex_d8.Thm_GlobalTheory_CompanionTheory_Ar_ClSch_chart_stalk
-- name    : GlobalTheory.CompanionTheory.Ar.ClSch.chart_stalk
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:32:41.488426+00:00
-- url     : https://prove2.me/theorems/56d8253e-84ce-41dd-816a-f4546ae48dc4
-- title:
--   Cl Sch: chart stalk
-- statement:
--   The Cl Sch construction uses the chart stalk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsProperIntegralModel.lean#L409-L459
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsProperIntegralModel.lean#L409-L459

import Mathlib
import Definitions.hex_43.hex_97.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CoordsAt
import Definitions.hex_d5.hex_54.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsProperIntegralModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ClSch
open AlgebraicGeometry CategoryTheory
variable {Ω : Type} [Field Ω] {X : Scheme.{0}}

theorem GlobalTheory.CompanionTheory.Ar.ClSch.chart_stalk {B : Type} [CommRing B] (θ : B →+* Ω) (j : Spec (.of B) ⟶ X) [IsOpenImmersion j]
    (ξ : Spec (CommRingCat.of Ω) ⟶ X) (hξ : ξ = Spec.map (CommRingCat.ofHom θ) ≫ j)
    (p : Spec (.of B)) (h : genPt ξ ⤳ j p) :
    ∃ φ : B →+* X.presheaf.stalk (j p),
      (∀ b, genMap ξ ⟨j p, h⟩ (φ b) = θ b) ∧ (∀ s, s ∉ p.asIdeal → IsUnit (φ s)) ∧
      ∀ t, ∃ a s, s ∉ p.asIdeal ∧ t * φ s = φ a := by sorry

-- Prove2me | Theorems.hex_55.hex_67.Thm_GlobalTheory_CompanionTheory_Ar_LatModel_span_chart_le
-- name    : GlobalTheory.CompanionTheory.Ar.LatModel.span_chart_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:06:54.879357+00:00
-- url     : https://prove2.me/theorems/5567fcb1-0a55-483b-9a6b-8ed2cbc0f4bf
-- title:
--   Lat Model: span chart le
-- statement:
--   The Lat Model construction uses the span chart le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/IsChartOfLineBundle.lean#L87-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/IsChartOfLineBundle.lean#L87-L105

import Mathlib
import Definitions.hex_4b.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EtaleLocalizationAtPrimeTensorOfLowHeight
import Definitions.hex_0a.hex_a5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_Bundle
import Definitions.hex_58.hex_b7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsChartOfLineBundle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LatModel
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
variable {E E' : Type} [AddCommGroup E] [Module Ω E] [AddCommGroup E'] [Module Ω E']
variable {ξ : Spec (CommRingCat.of Ω) ⟶ X}
variable {K : Type} [Fintype K] {ι : K → Type}

theorem GlobalTheory.CompanionTheory.Ar.LatModel.span_chart_le {y : (Σ k, ι k) → Ω} {c c' : (k : K) → ι k} {p : Cpt ξ} (h : InChart ξ (seg y) c p)
    (h' : InChart ξ (seg y) c' p) (a : K → ℤ) (e₀ : E) :
    Submodule.span (regAt ξ p) {(∏ k, y ⟨k, c' k⟩ ^ a k) • e₀} ≤
      Submodule.span (regAt ξ p) {(∏ k, y ⟨k, c k⟩ ^ a k) • e₀} := by sorry

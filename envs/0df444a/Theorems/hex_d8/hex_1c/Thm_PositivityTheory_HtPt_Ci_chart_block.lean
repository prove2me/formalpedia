-- Prove2me | Theorems.hex_d8.hex_1c.Thm_PositivityTheory_HtPt_Ci_chart_block
-- name    : PositivityTheory.HtPt.Ci.chart_block
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:44:04.50461+00:00
-- url     : https://prove2.me/theorems/d81c8e4f-6c2b-527d-9634-c3c90602150b
-- title:
--   Ci: chart block
-- statement:
--   The Ci construction uses the chart block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/CiIsDeg.lean#L16-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/CiIsDeg.lean#L16-L25

import Mathlib
import Definitions.hex_ed.hex_d5.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CurveSemiAbelianConjecture
import Definitions.hex_81.hex_15.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_SeparableFormGroupElementFixesUniquePositiveLine
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_75.hex_43.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_OfMem
import Definitions.hex_fa.hex_58.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CiIsDeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ci

theorem PositivityTheory.HtPt.Ci.chart_block {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {B : Type} [Fintype B]
    {J : B → Type} {y : (Σ k, J k) → Ω} {c : (k : B) → J k} {p : Cpt ξ} (hc : InChart ξ (segre y) c p) (k : B) :
    y ⟨k, c k⟩ ≠ 0 ∧ ∀ j, y ⟨k, j⟩ / y ⟨k, c k⟩ ∈ regAt ξ p := by sorry

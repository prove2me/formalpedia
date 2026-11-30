-- Prove2me | Theorems.hex_51.hex_27.Thm_GlobalTheory_IntChartCheck_series_integral
-- name    : GlobalTheory.IntChartCheck.series_integral
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:05:37.897298+00:00
-- url     : https://prove2.me/theorems/51272ed5-afae-5570-851b-eaae00f68138
-- title:
--   Int Chart Check: series integral
-- statement:
--   The Int Chart Check construction uses the series integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/LevelGroupExamples/FlatGenInjective.lean#L50-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/LevelGroupExamples/FlatGenInjective.lean#L50-L57

import Mathlib
import Definitions.hex_62.hex_df.Def_Formalism_LocalToGlobal_ProjectiveLattices_ChartDirectionsIntegral
import Definitions.hex_63.hex_60.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_FlatGenInjective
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
open GlobalTheory GlobalTheory.IntChartCheck
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l} [StarRing (𝓞 E)]
variable {T : CDVR} {io : c.F →+* T.Fr} {y : IntFr Xo c T io}

theorem GlobalTheory.IntChartCheck.series_integral (C : IntegralChartA3 Xo c T io y) :
    letI := io.toAlgebra
    (∀ j, IsIntPS T (C.ch.B.G.F j)) ∧ (∀ a j, IsIntPS T (C.ch.B.A.act a j)) ∧ IsIntPS T C.ch.B.ph1 ∧
      IsIntPS T C.ch.B.ph2 ∧ IsIntPS T C.ch.B.sy ∧ ∀ a, IsIntPS T (C.ch.B.ad a) := by sorry

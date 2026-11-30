-- Prove2me | Theorems.hex_8d.hex_7e.Thm_PositivityTheory_Xgf_pure_type_periods_span_whole_space
-- name    : PositivityTheory.Xgf.pure_type_periods_span_whole_space
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:56:23.40157+00:00
-- url     : https://prove2.me/theorems/8d7e3f41-e611-5306-a8d1-2f63b3f5334b
-- title:
--   Xgf: pure type periods span whole space
-- statement:
--   The Xgf construction uses the pure type periods span whole space property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/GPureSpan.lean#L11-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/GPureSpan.lean#L11-L35

import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_c5.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPureVectorsPeriodsSpan
import Definitions.hex_e3.hex_66.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_GPureSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Xgf

theorem PositivityTheory.Xgf.pure_type_periods_span_whole_space {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {g : ℕ}
    {ty : Fin g → (E →+* ℂ)} {P : D.La →+ (Fin g → ℂ)} (hP : IsPeriod D ty P) {n : ℕ} (hn : 0 < n)
    (h : ∀ y : D.La, ∃ a ∈ PureType.lat hP (sgnRt H true), ∃ b ∈ PureType.lat hP (sgnRt H false), n • y = a + b) :
    Submodule.span ℂ {v : Fin g → ℂ | ∃ (bo : Bool) (a : PureType.lat hP (sgnRt H bo)), P a = v} = ⊤ := by sorry

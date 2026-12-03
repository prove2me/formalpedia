-- Prove2me | Theorems.hex_d6.hex_c4.Thm_P2M_PositivityTheory_Xgp_c_sqsys_join_v__f6d054670c0b
-- name    : P2M_PositivityTheory_Xgp_c_sqsys_join_v__f6d054670c0b
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T00:05:28.130758+00:00
-- url     : https://prove2.me/theorems/d6c426a2-a4d0-51ad-a7f8-5c5316875e3d
-- title:
--   P2 M Positivity Theory Xgp c sqsys join v  f6d054670c0b: P2 M Positivity Theory Xgp c sqsys join v  f6d054670c0b
-- statement:
--   The P2 M Positivity Theory Xgp c sqsys join v  f6d054670c0b construction uses the P2 M Positivity Theory Xgp c sqsys join v  f6d054670c0b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/LocalAnalyticSectionCoords.lean#L24-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/LocalAnalyticSectionCoords.lean#L24-L24

import Mathlib
import Definitions.hex_50.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogPeriodStatement
import Definitions.hex_55.hex_11.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticFifth
import Definitions.hex_52.hex_36.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticFirst
import Definitions.hex_54.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverFramesAtPointStatement
import Definitions.hex_6c.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticEighthStatement
import Definitions.hex_ad.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticSecondStatement
import Definitions.hex_e5.hex_0d.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_PullDegSome
import Definitions.hex_1e.hex_55.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_LocalAnalyticSectionCoords
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.CovMap PositivityTheory.Xgp.c_algsq
noncomputable section
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_sqsys
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_PositivityTheory_Xgp_c_sqsys_join_v__f6d054670c0b {R : Type} (k₀ : K) (z₀ z₁ : (Σ k, ι k) → R) : joinPt k₀ z₀ z₁ ∘ v₀ k₀ = z₀ := by sorry

alias «PositivityTheory».«Xgp».«c_sqsys».«join_v₀» := P2M_PositivityTheory_Xgp_c_sqsys_join_v__f6d054670c0b

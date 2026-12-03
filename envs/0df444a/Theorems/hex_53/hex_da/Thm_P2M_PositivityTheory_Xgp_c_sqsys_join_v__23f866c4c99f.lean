-- Prove2me | Theorems.hex_53.hex_da.Thm_P2M_PositivityTheory_Xgp_c_sqsys_join_v__23f866c4c99f
-- name    : P2M_PositivityTheory_Xgp_c_sqsys_join_v__23f866c4c99f
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T00:05:35.094787+00:00
-- url     : https://prove2.me/theorems/53dab87d-9716-5169-8339-7e0791393849
-- title:
--   P2 M Positivity Theory Xgp c sqsys join v  23f866c4c99f: P2 M Positivity Theory Xgp c sqsys join v  23f866c4c99f
-- statement:
--   The P2 M Positivity Theory Xgp c sqsys join v  23f866c4c99f construction uses the P2 M Positivity Theory Xgp c sqsys join v  23f866c4c99f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/LocalAnalyticSectionCoords.lean#L26-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/LocalAnalyticSectionCoords.lean#L26-L35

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

theorem P2M_PositivityTheory_Xgp_c_sqsys_join_v__23f866c4c99f {R : Type} {k₀ : K} {z₀ z₁ : (Σ k, ι k) → R} (h : ∀ k, k ≠ k₀ → ∀ m, z₀ ⟨k, m⟩ = z₁ ⟨k, m⟩) :
    joinPt k₀ z₀ z₁ ∘ v₁ k₀ = z₁ := by sorry

alias «PositivityTheory».«Xgp».«c_sqsys».«join_v₁» := P2M_PositivityTheory_Xgp_c_sqsys_join_v__23f866c4c99f

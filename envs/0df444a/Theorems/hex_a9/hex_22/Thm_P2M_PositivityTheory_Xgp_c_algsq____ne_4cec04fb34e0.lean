-- Prove2me | Theorems.hex_a9.hex_22.Thm_P2M_PositivityTheory_Xgp_c_algsq____ne_4cec04fb34e0
-- name    : P2M_PositivityTheory_Xgp_c_algsq____ne_4cec04fb34e0
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T23:46:17.938488+00:00
-- url     : https://prove2.me/theorems/a9221dca-c66c-555e-b11d-a3af42739bc5
-- title:
--   P2 M Positivity Theory Xgp c algsq    ne 4cec04fb34e0: P2 M Positivity Theory Xgp c algsq    ne 4cec04fb34e0
-- statement:
--   The P2 M Positivity Theory Xgp c algsq    ne 4cec04fb34e0 construction uses the P2 M Positivity Theory Xgp c algsq    ne 4cec04fb34e0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/PullDegSome.lean#L17-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/PullDegSome.lean#L17-L17

import Mathlib
import Definitions.hex_50.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogPeriodStatement
import Definitions.hex_e5.hex_0d.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_PullDegSome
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
open GlobalTheory.CompanionTheory.Ar.PB.WSq
noncomputable section
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_algsq
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_PositivityTheory_Xgp_c_algsq____ne_4cec04fb34e0 {k₀ k : K} (h : k ≠ k₀) : κ₁ k₀ k = some k := by sorry

alias «PositivityTheory».«Xgp».«c_algsq».«κ₁_ne» := P2M_PositivityTheory_Xgp_c_algsq____ne_4cec04fb34e0

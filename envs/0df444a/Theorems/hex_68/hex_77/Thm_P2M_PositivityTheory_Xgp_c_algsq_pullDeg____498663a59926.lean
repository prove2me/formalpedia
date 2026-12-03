-- Prove2me | Theorems.hex_68.hex_77.Thm_P2M_PositivityTheory_Xgp_c_algsq_pullDeg____498663a59926
-- name    : P2M_PositivityTheory_Xgp_c_algsq_pullDeg____498663a59926
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T23:46:32.626465+00:00
-- url     : https://prove2.me/theorems/6877a8d6-aaf6-5092-9880-faf54aa8c854
-- title:
--   P2 M Positivity Theory Xgp c algsq pull Deg    498663a59926: P2 M Positivity Theory Xgp c algsq pull Deg    498663a59926
-- statement:
--   The P2 M Positivity Theory Xgp c algsq pull Deg    498663a59926 construction uses the P2 M Positivity Theory Xgp c algsq pull Deg    498663a59926 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/PullDegSome.lean#L81-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/PullDegSome.lean#L81-L104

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

theorem P2M_PositivityTheory_Xgp_c_algsq_pullDeg____498663a59926 (k₀ : K) (xi : K → ℤ) (o : Option K) :
    pullDeg (κ₁ k₀) xi o = o.elim (xi k₀) fun k => if k = k₀ then 0 else xi k := by sorry

alias «PositivityTheory».«Xgp».«c_algsq».«pullDeg_κ₁» := P2M_PositivityTheory_Xgp_c_algsq_pullDeg____498663a59926

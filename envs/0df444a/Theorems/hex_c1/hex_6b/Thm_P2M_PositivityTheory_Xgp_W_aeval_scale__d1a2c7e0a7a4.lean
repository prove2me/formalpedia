-- Prove2me | Theorems.hex_c1.hex_6b.Thm_P2M_PositivityTheory_Xgp_W_aeval_scale__d1a2c7e0a7a4
-- name    : P2M_PositivityTheory_Xgp_W_aeval_scale__d1a2c7e0a7a4
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T23:00:00.267156+00:00
-- url     : https://prove2.me/theorems/c16b713d-54ef-55da-938b-95161229adf2
-- title:
--   P2 M Positivity Theory Xgp W aeval scale  d1a2c7e0a7a4: P2 M Positivity Theory Xgp W aeval scale  d1a2c7e0a7a4
-- statement:
--   The P2 M Positivity Theory Xgp W aeval scale  d1a2c7e0a7a4 construction uses the P2 M Positivity Theory Xgp W aeval scale  d1a2c7e0a7a4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/IsBlockMapInitialVertex.lean#L154-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/IsBlockMapInitialVertex.lean#L154-L156

import Mathlib
import Definitions.hex_21.hex_c4.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MCoordIdealLeOfHomog
import Definitions.hex_21.hex_64.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverTransferIdealEq
import Definitions.hex_74.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PullbackPullback
import Definitions.hex_89.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFnFieldTrdeg
import Definitions.hex_d9.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PDiagFormDiv
import Definitions.hex_43.hex_15.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_IsBlockMapInitialVertex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.W
attribute [local instance 2000] PositivityTheory.Xgp.W.intAlg2
open GlobalTheory.CompanionTheory.Ar.PB.CovGraph.GenIdeal GlobalTheory.CompanionTheory.Ar.PB.WSq
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {L : Type} [Field L]
variable (y : (Σ k, ι k) → Φ) (k₀ : K) (A B : ι k₀ → Φ)
variable {y k₀ B}

theorem P2M_PositivityTheory_Xgp_W_aeval_scale__d1a2c7e0a7a4 {R : Type} [Field R] (u : K → R) (w : (Σ k, ι k) → R) {s : MRing ι} {d : K → ℕ}
    (hs : IsMultiHomog s d) : aeval (fun p => u p.1 * w p) s = (∏ k, u k ^ d k) * aeval w s := by sorry

alias «PositivityTheory».«Xgp».«W».«aeval_scale'» := P2M_PositivityTheory_Xgp_W_aeval_scale__d1a2c7e0a7a4

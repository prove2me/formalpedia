-- Prove2me | Theorems.hex_4b.hex_c2.Thm_PositivityTheory_Xgp_W_arith_pen
-- name    : PositivityTheory.Xgp.W.arith_pen
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T23:00:18.81476+00:00
-- url     : https://prove2.me/theorems/4bc27432-d94d-5aaf-9349-99b826dd3f95
-- title:
--   W: arith pen
-- statement:
--   The W construction uses the arith pen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/IsBlockMapInitialVertex.lean#L273-L326
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/IsBlockMapInitialVertex.lean#L273-L326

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
open CoordinateConeArithVar

theorem PositivityTheory.Xgp.W.arith_pen [CharZero Φ] {cf : Φ} {e : K → ℤ} {c : ∀ k, ι k} (hc : ∀ k, y ⟨k, c k⟩ ≠ 0)
    (Fr : PenFrame y k₀ B cf e y c) {d : ℕ} (hY : IsArithVar (mCoordIdeal y) (d + 1)) :
    IsArithVar (mCoordIdeal (penCo y k₀ (fun m => y ⟨k₀, m⟩) B RatFunc.X)) (d + 2) ∧
      IsArithVar (mCoordIdeal (ext2 y k₀ fun m => y ⟨k₀, m⟩)) (d + 1) := by sorry

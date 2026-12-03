-- Prove2me | Theorems.hex_52.hex_51.Thm_P2M_PositivityTheory_Xgp_W_PenFrame__A_5d6a88e9bffc
-- name    : P2M_PositivityTheory_Xgp_W_PenFrame__A_5d6a88e9bffc
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T23:01:24.167762+00:00
-- url     : https://prove2.me/theorems/52510c13-396b-5bb1-8ffb-b3b862517b30
-- title:
--   P2 M Positivity Theory Xgp W Pen Frame  A 5d6a88e9bffc: P2 M Positivity Theory Xgp W Pen Frame  A 5d6a88e9bffc
-- statement:
--   The P2 M Positivity Theory Xgp W Pen Frame  A 5d6a88e9bffc construction uses the P2 M Positivity Theory Xgp W Pen Frame  A 5d6a88e9bffc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/IsMultiHomogMonoX.lean#L162-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/IsMultiHomogMonoX.lean#L162-L165

import Mathlib
import Definitions.hex_43.hex_15.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_IsBlockMapInitialVertex
import Definitions.hex_80.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PDiagDiv
import Definitions.hex_1c.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PDiagOrd
import Definitions.hex_93.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PDiagOrdOne
import Definitions.hex_8a.hex_cf.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_IsMultiHomogMonoX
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
attribute [local instance 2000] PositivityTheory.Xgp.W.intAlg5
open GlobalTheory.CompanionTheory.Ar.PB.CovGraph.GenIdeal GlobalTheory.CompanionTheory.Ar.PB.WSq
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {L : Type} [Field L]
open GroundTheory.Heights₂.Heights.Inter
variable {y : (Σ k, ι k) → Φ} {k₀ : K} {B : ι k₀ → Φ} {cf : Φ} {e : K → ℤ}
open PositivityTheory.Xgp.W.PenFrame
variable {z : (Σ k, ι k) → L} {c : ∀ k, ι k} (Fr : PenFrame y k₀ B cf e z c)

theorem P2M_PositivityTheory_Xgp_W_PenFrame__A_5d6a88e9bffc : ∑ m, Fr.α m * y ⟨k₀, m⟩ = Fr.ε⁻¹ := by sorry

alias «PositivityTheory».«Xgp».«W».«PenFrame».«αA» := P2M_PositivityTheory_Xgp_W_PenFrame__A_5d6a88e9bffc

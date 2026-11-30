-- Prove2me | Theorems.hex_cc.hex_bb.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Flat_Bound__abs_ep_le_c4974550d733
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_Flat_Bound__abs_ep_le_c4974550d733
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:32:40.26313+00:00
-- url     : https://prove2.me/theorems/ccbbec57-654b-500f-b220-f9a21270089d
-- title:
--   P2 M Global Theory Companion Theory Ar Flat Bound  abs ep le c4974550d733: P2 M Global Theory Companion Theory Ar Flat Bound  abs ep le c4974550d733
-- statement:
--   The P2 M Global Theory Companion Theory Ar Flat Bound  abs ep le c4974550d733 construction uses the P2 M Global Theory Companion Theory Ar Flat Bound  abs ep le c4974550d733 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/RootSurvey/GeometrySurvey/ExistsTopDegreeCoefficientFormAndEqOnTopForms.lean#L52-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/RootSurvey/GeometrySurvey/ExistsTopDegreeCoefficientFormAndEqOnTopForms.lean#L52-L79

import Mathlib
import Definitions.hex_7f.hex_ff.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_PropFTop
import Definitions.hex_92.hex_81.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HBBound
import Definitions.hex_b0.hex_11.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_DegreeOfIsIntersectionSystem
import Definitions.hex_b2.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_MetricLocal
import Definitions.hex_25.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_PrimeLogSum
import Definitions.hex_59.hex_2f.Def_Development_AutomorphicSpectrum_RootSurvey_GeometrySurvey_ExistsTopDegreeCoefficientFormAndEqOnTopForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.Top
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.Bound₂
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}
variable (T : RootTower Ψ N) (II : IntersectionSystem)
omit [Fintype Ψ] [DecidableEq Ψ]

theorem P2M_GlobalTheory_CompanionTheory_Ar_Flat_Bound__abs_ep_le_c4974550d733 {j p : ℕ} (hj : j ≤ N) (hp : 2 ≤ p) (fr : ℕ → Ψ ⊕ Ψ) : |ep N j p fr| ≤ N / ((p : ℝ) - 1) := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«Flat».«Bound₂».«abs_ep_le» := P2M_GlobalTheory_CompanionTheory_Ar_Flat_Bound__abs_ep_le_c4974550d733

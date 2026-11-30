-- Prove2me | Theorems.hex_d7.hex_87.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Flat_Bound__delta_one_e1bda768a74e
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_Flat_Bound__delta_one_e1bda768a74e
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:30:39.244821+00:00
-- url     : https://prove2.me/theorems/d7874088-f879-577a-9f78-9911f8c4c2d4
-- title:
--   P2 M Global Theory Companion Theory Ar Flat Bound  delta one e1bda768a74e: P2 M Global Theory Companion Theory Ar Flat Bound  delta one e1bda768a74e
-- statement:
--   The P2 M Global Theory Companion Theory Ar Flat Bound  delta one e1bda768a74e construction uses the P2 M Global Theory Companion Theory Ar Flat Bound  delta one e1bda768a74e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/RootSurvey/GeometrySurvey/ExistsTopDegreeCoefficientFormAndEqOnTopForms.lean#L39-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/RootSurvey/GeometrySurvey/ExistsTopDegreeCoefficientFormAndEqOnTopForms.lean#L39-L46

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

theorem P2M_GlobalTheory_CompanionTheory_Ar_Flat_Bound__delta_one_e1bda768a74e {j : ℕ} (hj : j ≤ N) (p : ℕ) (τ : Ψ) (fr : ℕ → Ψ ⊕ Ψ) (Q : RP Ψ N) :
    deltaTerm j p τ fr 1 Q = ep N j p fr * Real.log p * degFl Q := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«Flat».«Bound₂».«delta_one» := P2M_GlobalTheory_CompanionTheory_Ar_Flat_Bound__delta_one_e1bda768a74e

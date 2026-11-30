-- Prove2me | Theorems.hex_4c.hex_40.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Flat_Bound__degFl_C_mul_9536eca14f75
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_Flat_Bound__degFl_C_mul_9536eca14f75
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:32:16.699062+00:00
-- url     : https://prove2.me/theorems/4c40c984-eeca-56db-b348-b2b399267a2f
-- title:
--   P2 M Global Theory Companion Theory Ar Flat Bound  deg Fl C mul 9536eca14f75: P2 M Global Theory Companion Theory Ar Flat Bound  deg Fl C mul 9536eca14f75
-- statement:
--   The P2 M Global Theory Companion Theory Ar Flat Bound  deg Fl C mul 9536eca14f75 construction uses the P2 M Global Theory Companion Theory Ar Flat Bound  deg Fl C mul 9536eca14f75 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/RootSurvey/GeometrySurvey/ExistsTopDegreeCoefficientFormAndEqOnTopForms.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/RootSurvey/GeometrySurvey/ExistsTopDegreeCoefficientFormAndEqOnTopForms.lean#L16-L19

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

theorem P2M_GlobalTheory_CompanionTheory_Ar_Flat_Bound__degFl_C_mul_9536eca14f75 (a : ℝ) (Q : RP Ψ N) : degFl (C a * Q) = a * degFl Q := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«Flat».«Bound₂».«degFl_C_mul» := P2M_GlobalTheory_CompanionTheory_Ar_Flat_Bound__degFl_C_mul_9536eca14f75

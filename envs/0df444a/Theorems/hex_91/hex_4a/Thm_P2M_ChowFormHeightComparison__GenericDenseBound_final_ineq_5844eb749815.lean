-- Prove2me | Theorems.hex_91.hex_4a.Thm_P2M_ChowFormHeightComparison__GenericDenseBound_final_ineq_5844eb749815
-- name    : P2M_ChowFormHeightComparison__GenericDenseBound_final_ineq_5844eb749815
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:36:43.763579+00:00
-- url     : https://prove2.me/theorems/914a61ca-22cc-5ea4-b14b-1338c12f2e99
-- title:
--   P2 M Chow Form Height Comparison  Generic Dense Bound final ineq 5844eb749815: P2 M Chow Form Height Comparison  Generic Dense Bound final ineq 5844eb749815
-- statement:
--   The P2 M Chow Form Height Comparison  Generic Dense Bound final ineq 5844eb749815 construction uses the P2 M Chow Form Height Comparison  Generic Dense Bound final ineq 5844eb749815 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/FiniteTypeSections.lean#L35-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/FiniteTypeSections.lean#L35-L42

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_ac.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsModelOf
import Definitions.hex_96.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecZEqZeroOfGenVal
import Definitions.hex_77.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsRatSecOfPull
import Definitions.hex_11.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotIsChowFormIntLineZero
import Definitions.hex_6d.hex_21.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_ContinuousAeval
import Definitions.hex_73.hex_0a.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_FiniteTypeSections
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Points GlobalTheory.ChartGlue GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.GenericDenseBound
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)

theorem P2M_ChowFormHeightComparison__GenericDenseBound_final_ineq_5844eb749815 {a Q t : ℝ} {τ : ℕ} (hQ : 0 ≤ Q) (h : a ≤ Real.exp (2 * (τ : ℝ) * t) * Q ^ τ) :
    a * Real.exp (-((τ : ℝ) * Real.log Q)) ≤ Real.exp (2 * (τ : ℝ) * t) := by sorry

alias «ChowFormHeightComparison₂».«GenericDenseBound».«final_ineq» := P2M_ChowFormHeightComparison__GenericDenseBound_final_ineq_5844eb749815

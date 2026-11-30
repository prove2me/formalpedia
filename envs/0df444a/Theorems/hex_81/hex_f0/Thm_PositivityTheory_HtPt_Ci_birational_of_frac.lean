-- Prove2me | Theorems.hex_81.hex_f0.Thm_PositivityTheory_HtPt_Ci_birational_of_frac
-- name    : PositivityTheory.HtPt.Ci.birational_of_frac
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:43:59.966394+00:00
-- url     : https://prove2.me/theorems/81f00df2-1b8c-5191-83ba-3b3dd6fa143c
-- title:
--   Ci: birational of frac
-- statement:
--   The Ci construction uses the birational of frac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/CiField.lean#L59-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/CiField.lean#L59-L69

import Mathlib
import Definitions.hex_ed.hex_d5.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CurveSemiAbelianConjecture
import Definitions.hex_81.hex_15.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_SeparableFormGroupElementFixesUniquePositiveLine
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_28.hex_18.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsCurveOfFunctionField
import Definitions.hex_df.hex_44.Def_ReciprocityTheory_CommutativeAlgebra_PolynomialHeights_HeightAddRingKrullDimQuotientMvPolynomialField
import Definitions.hex_29.hex_88.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GfForms
import Definitions.hex_c1.hex_5a.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CiField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ci
open MvPolynomial PositivityTheory.HtPt.Gf
variable {B : Type} [Fintype B] {J : B → Type} [∀ k, Fintype (J k)] {K : Type} [Field K]

theorem PositivityTheory.HtPt.Ci.birational_of_frac {w : (Σ k, J k) → K} {c : ∀ k, J k} (hc : ∀ k, w ⟨k, c k⟩ = 1)
    (hfr : ∀ s : K, ∃ f g : MRing J, aeval w g ≠ 0 ∧ aeval w f = s * aeval w g) : Birational w := by sorry

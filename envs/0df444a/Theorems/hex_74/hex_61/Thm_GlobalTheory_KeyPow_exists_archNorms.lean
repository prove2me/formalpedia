-- Prove2me | Theorems.hex_74.hex_61.Thm_GlobalTheory_KeyPow_exists_archNorms
-- name    : GlobalTheory.KeyPow.exists_archNorms
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T10:17:49.643359+00:00
-- url     : https://prove2.me/theorems/74612433-dd4c-4279-84fb-e870e96edf73
-- title:
--   Key Pow: exists arch Norms
-- statement:
--   The Key Pow construction uses the exists arch Norms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/FundamentalDomains/KeyFormulaPowOfKeyFormula.lean#L201-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/FundamentalDomains/KeyFormulaPowOfKeyFormula.lean#L201-L205

import Mathlib
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_6d.hex_9d.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_KeyFormulaPowOfKeyFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.KeyPow

theorem GlobalTheory.KeyPow.exists_archNorms (hU : ThetaUnifAV) {K : Type} [Field K] (x : KeyIn K) :
    ∃ nth nη : (K →+* ℂ) → ℝ, ∀ σ : K →+* ℂ, ∃ x' : KeyIn ℂ, KeyPB x' x σ ∧ IsArchNorm x' (nth σ) (nη σ) := by sorry

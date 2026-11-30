-- Prove2me | Theorems.hex_6c.hex_16.Thm_GlobalTheory_KeyPow_sum_log_norm_eq_finsum
-- name    : GlobalTheory.KeyPow.sum_log_norm_eq_finsum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:48:57.979881+00:00
-- url     : https://prove2.me/theorems/6c16ba90-131e-5583-aebf-abf843e51e41
-- title:
--   Key Pow: sum log norm eq finsum
-- statement:
--   The Key Pow construction uses the sum log norm eq finsum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/FundamentalDomains/KeyFormulaPowOfKeyFormula.lean#L66-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/FundamentalDomains/KeyFormulaPowOfKeyFormula.lean#L66-L106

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

theorem GlobalTheory.KeyPow.sum_log_norm_eq_finsum {K : Type} [Field K] [NumberField K] {z : K} (hz : z ≠ 0)
    (c : HeightOneSpectrum (𝓞 K) → ℤ) (hc : ∀ 𝔭, 𝔭.valuation K z = WithZero.exp (-c 𝔭)) :
    (Function.support c).Finite ∧
      ∑ σ : K →+* ℂ, Real.log ‖σ z‖ = ∑ᶠ 𝔭, (c 𝔭 : ℝ) * Real.log (Ideal.absNorm 𝔭.asIdeal) := by sorry

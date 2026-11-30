-- Prove2me | Theorems.hex_5a.hex_05.Thm_GlobalTheory_CompanionTheory_Ar_Num_mixDiff_mul_leibniz
-- name    : GlobalTheory.CompanionTheory.Ar.Num.mixDiff_mul_leibniz
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T09:22:53.672144+00:00
-- url     : https://prove2.me/theorems/5a05e468-608a-5f3e-8405-2a0225e6be15
-- title:
--   Num: mix Diff mul leibniz
-- statement:
--   The Num construction uses the mix Diff mul leibniz property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/RootPowerSumMixedExpansion.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/RootPowerSumMixedExpansion.lean#L12-L15

import Mathlib
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_73.hex_00.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ExistsMixedDifferenceExpansionStatement
import Definitions.hex_c7.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_PowerSumMixedExpansionStatement
import Definitions.hex_35.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RootPowerSumMixedExpansion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top GroundTheory.Heights₂.Heights.ModelLeaves
open ReciprocityTheory.ChartRestriction.G.Geo (HermLine IsSmoothHerm IsArithVar IsHorizontal mcPts mCoordIdeal IsIntersectionFamily IsIntersectionSystem IntersectionSystem ptsIntegral geoNum charOf recR arInt ChartBundle chartRing)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num

theorem GlobalTheory.CompanionTheory.Ar.Num.mixDiff_mul_leibniz {σ : Type} (A B : MvPolynomial σ ℝ) :
    mixDiff (A * B) = mixDiff A * rename Sum.inl B + rename Sum.inr A * mixDiff B := by sorry

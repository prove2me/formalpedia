-- Prove2me | Theorems.hex_7e.hex_19.Thm_GlobalTheory_CompanionTheory_Ar_Num_Places_isMultiHomog_map
-- name    : GlobalTheory.CompanionTheory.Ar.Num.Places.isMultiHomog_map
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T02:26:08.40833+00:00
-- url     : https://prove2.me/theorems/7e19ce73-fc93-5205-b195-fd6e4c0da328
-- title:
--   Places: is Multi Homog map
-- statement:
--   The Places construction uses the is Multi Homog map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/FinitePlacesModelFamily.lean#L58-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/FinitePlacesModelFamily.lean#L58-L64

import Mathlib
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_cd.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_OfSteps
import Definitions.hex_f0.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_DivCycleMapLocalisation
import Definitions.hex_fd.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_VerticalNumberZeroOfHorizontalStatement
import Definitions.hex_b9.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_VerticalNumberLocalCycleStatement
import Definitions.hex_75.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_PointIdealComapPrimeLiftStatement
import Definitions.hex_53.hex_54.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_LocalizationModelOverPlaceStatement
import Definitions.hex_e3.hex_70.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ResidueModelAtPrimeStatement
import Definitions.hex_cf.hex_90.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FinitePlacesModelFamily
import Theorems.hex_93.hex_ce.Thm_GlobalTheory_CompanionTheory_Ar_Num_isMultiHomog_map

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
set_option maxSynthPendingDepth 1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.Places
variable {K : Type} {ι : K → Type}

theorem GlobalTheory.CompanionTheory.Ar.Num.Places.isMultiHomog_map [DecidableEq K] {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    {G : MRing ι R} {b : K → ℕ} (hG : IsMultiHomog G b) : IsMultiHomog (MvPolynomial.map φ G) b := by sorry

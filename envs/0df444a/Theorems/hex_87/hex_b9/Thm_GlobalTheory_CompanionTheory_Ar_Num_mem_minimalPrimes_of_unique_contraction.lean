-- Prove2me | Theorems.hex_87.hex_b9.Thm_GlobalTheory_CompanionTheory_Ar_Num_mem_minimalPrimes_of_unique_contraction
-- name    : GlobalTheory.CompanionTheory.Ar.Num.mem_minimalPrimes_of_unique_contraction
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T01:43:01.218189+00:00
-- url     : https://prove2.me/theorems/87b903fa-0675-5901-9296-f1122b5a7109
-- title:
--   Num: mem minimal Primes of unique contraction
-- statement:
--   The Num construction uses the mem minimal Primes of unique contraction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/PowerSumsVanishAtPlaces.lean#L42-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/PowerSumsVanishAtPlaces.lean#L42-L51

import Mathlib
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_f2.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PMinimalPrimeMultiHomog
import Definitions.hex_75.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_PointIdealComapPrimeLiftStatement
import Definitions.hex_53.hex_54.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_LocalizationModelOverPlaceStatement
import Definitions.hex_e3.hex_70.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ResidueModelAtPrimeStatement
import Definitions.hex_62.hex_23.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_PowerSumsVanishAtPlaces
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

theorem GlobalTheory.CompanionTheory.Ar.Num.mem_minimalPrimes_of_unique_contraction {S T : Type} [CommRing S] [CommRing T] (ψ : S →+* T)
    {J₀ W₀ : Ideal S} {Pa Ja Wa : Ideal T} (hW₀ : W₀ ∈ J₀.minimalPrimes) (hWa : Wa.IsPrime) (hJa : Ja ≤ Wa)
    (hc : Wa.comap ψ = W₀) (hJ : J₀ ≤ Ja.comap ψ) (hP : Pa ≤ Ja)
    (hu : ∀ Q : Ideal T, Q.IsPrime → Pa ≤ Q → Q.comap ψ = W₀ → Q = Wa) : Wa ∈ Ja.minimalPrimes := by sorry

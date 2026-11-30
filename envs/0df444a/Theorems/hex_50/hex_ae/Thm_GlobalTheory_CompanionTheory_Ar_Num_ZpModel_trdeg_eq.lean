-- Prove2me | Theorems.hex_50.hex_ae.Thm_GlobalTheory_CompanionTheory_Ar_Num_ZpModel_trdeg_eq
-- name    : GlobalTheory.CompanionTheory.Ar.Num.ZpModel.trdeg_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:03:42.81114+00:00
-- url     : https://prove2.me/theorems/50aed65c-2081-5d3d-9656-8ddee9b2a072
-- title:
--   Zp Model: trdeg eq
-- statement:
--   The Zp Model construction uses the trdeg eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/IsMultiProjPrimeExtTo.lean#L124-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/IsMultiProjPrimeExtTo.lean#L124-L186

import Mathlib
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_9a.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDvrConeDimTrdeg
import Definitions.hex_33.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_AssemblyDimensionInequality
import Definitions.hex_84.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_IsVerticalDivOfIsVerticalDivisorAlt
import Definitions.hex_59.hex_01.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsMultiProjPrimeExtTo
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.ZpModel
noncomputable section
attribute [local instance] MvPolynomial.algebraMvPolynomial
variable {K : Type} (ι : K → Type) (p : Nat.Primes)
attribute [local instance] isLocalization_consts
variable {ι} {P : Ideal (MRing ι ℤ)}

theorem GlobalTheory.CompanionTheory.Ar.Num.ZpModel.trdeg_eq (hP : P.IsPrime) (hC : P.comap (C : ℤ →+* MRing ι ℤ) = ⊥) :
    Algebra.trdeg (ZP p) (MRing ι (ZP p) ⧸ extTo (ZP p) P) = Algebra.trdeg ℤ (MRing ι ℤ ⧸ P) := by sorry

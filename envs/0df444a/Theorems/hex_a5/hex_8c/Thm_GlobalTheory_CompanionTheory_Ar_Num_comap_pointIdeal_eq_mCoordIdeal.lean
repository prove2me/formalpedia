-- Prove2me | Theorems.hex_a5.hex_8c.Thm_GlobalTheory_CompanionTheory_Ar_Num_comap_pointIdeal_eq_mCoordIdeal
-- name    : GlobalTheory.CompanionTheory.Ar.Num.comap_pointIdeal_eq_mCoordIdeal
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:10:56.642287+00:00
-- url     : https://prove2.me/theorems/a58cbd2f-c907-525e-ad0f-946895e1690e
-- title:
--   Num: comap point Ideal eq m Coord Ideal
-- statement:
--   The Num construction uses the comap point Ideal eq m Coord Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/PointIdealComapPrimeLift.lean#L25-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/PointIdealComapPrimeLift.lean#L25-L29

import Mathlib
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_2b.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ConstantsMonomialApproximation
import Definitions.hex_df.hex_f1.Def_Development_WeilBound_CoreStatements_IdealCycleValues_LengthLocQuot
import Definitions.hex_7d.hex_15.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_PointIdealComapPrimeLift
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
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
  {A : Type} [CommRing A] [Algebra A Ω]

theorem GlobalTheory.CompanionTheory.Ar.Num.comap_pointIdeal_eq_mCoordIdeal (y : (Σ k, ι k) → Ω) :
    (pointIdeal A y).comap (MvPolynomial.map (Int.castRingHom A)) = mCoordIdeal y := by sorry

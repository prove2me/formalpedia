-- Prove2me | Theorems.hex_50.hex_0f.Thm_GlobalTheory_CompanionTheory_Ar_Num_intNumL_of_isFibreComp
-- name    : GlobalTheory.CompanionTheory.Ar.Num.intNumL_of_isFibreComp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T01:42:33.538829+00:00
-- url     : https://prove2.me/theorems/500f4225-074c-5ac3-b08b-2d5b9ecaccc4
-- title:
--   Num: int Num L of is Fibre Comp
-- statement:
--   The Num construction uses the int Num L of is Fibre Comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/PowerSumsVanishAtPlaces.lean#L165-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/PowerSumsVanishAtPlaces.lean#L165-L177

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

theorem GlobalTheory.CompanionTheory.Ar.Num.intNumL_of_isFibreComp {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
    {Ω : Type} [Field Ω] (y : (Σ k, ι k) → Ω) {A : Type} [CommRing A] [Algebra A Ω] [IsDedekindDomain A]
    [Module.Finite ℤ A] (hconst : HasConstants ℤ A y) (p : ℕ) [Fact p.Prime] (m : Ideal A) [m.IsPrime]
    (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra A O] [IsLocalization.AtPrime O m]
    [Algebra O Ω] [IsScalarTower A O Ω] (hpm : (p : A) ∈ m) (fd : ℕ) (hcard : Nat.card (A ⧸ m) = p ^ fd)
    {W' : Ideal (MRing ι O)} (hW : IsFibreComp (pointIdeal O y) W') (l : List (K → ℤ)) :
    intNumL (ZMod p) (extTo (ZMod p) (W'.comap (MvPolynomial.map (Int.castRingHom O)))) l =
      (fd : ℤ) * vNumL W' l := by sorry

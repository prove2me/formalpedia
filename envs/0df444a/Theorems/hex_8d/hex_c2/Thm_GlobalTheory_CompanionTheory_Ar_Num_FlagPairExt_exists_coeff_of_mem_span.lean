-- Prove2me | Theorems.hex_8d.hex_c2.Thm_GlobalTheory_CompanionTheory_Ar_Num_FlagPairExt_exists_coeff_of_mem_span
-- name    : GlobalTheory.CompanionTheory.Ar.Num.FlagPairExt.exists_coeff_of_mem_span
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T09:26:02.483639+00:00
-- url     : https://prove2.me/theorems/8dc2144a-1daf-5d71-a8b3-0b843b8d87ee
-- title:
--   Flag Pair Ext: exists coeff of mem span
-- statement:
--   The Flag Pair Ext construction uses the exists coeff of mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ModelDescentValuationFibre.lean#L232-L256
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ModelDescentValuationFibre.lean#L232-L256

import Mathlib
import Definitions.hex_2e.hex_4d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsPreFamilyOfLatticeFamilyTwo
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_48.hex_f8.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_Cartier
import Definitions.hex_f4.hex_47.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinGradedFrameIff
import Definitions.hex_bd.hex_80.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemSpanOverOfMem
import Definitions.hex_5a.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocFreeMapMkQIff
import Definitions.hex_37.hex_01.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ModelDescentValuationFibre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.FlagPairExt
noncomputable section
variable {O Ω O' Ω' : Type} [CommRing O] [Field Ω] [Algebra O Ω] [CommRing O'] [Algebra O O']
  [Field Ω'] [Algebra Ω Ω'] [Algebra O' Ω'] [Algebra O Ω'] [IsScalarTower O O' Ω']
  [IsScalarTower O Ω Ω'] {K : Type} [Fintype K] {J : K → Type}
variable {r : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Num.FlagPairExt.exists_coeff_of_mem_span {ι : Type} (x' : ι → Ω') (c : ι) (R : Subalgebra O Ω)
    (hR : ∀ a ∈ R, algebraMap Ω Ω' a ∈ chartRing O' x' c) (L : AddSubgroup (Fin r → Ω))
    (u : Fin r → Fin r → Ω)
    (hgen : ∀ v ∈ L, ∃ a : Fin r → Ω, (∀ j, a j ∈ R) ∧ v = ∑ j, a j • u j) (e : Fin r → Ω')
    (he : e ∈ spanOver (chartRing O' x' c) (bcMap Ω Ω' (Fin r) '' (L : Set (Fin r → Ω)))) :
    ∃ a : Fin r → Ω', (∀ j, a j ∈ chartRing O' x' c) ∧
      e = ∑ j, a j • bcMap Ω Ω' (Fin r) (u j) := by sorry

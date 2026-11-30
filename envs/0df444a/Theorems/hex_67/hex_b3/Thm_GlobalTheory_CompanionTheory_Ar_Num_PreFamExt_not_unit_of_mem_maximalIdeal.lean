-- Prove2me | Theorems.hex_67.hex_b3.Thm_GlobalTheory_CompanionTheory_Ar_Num_PreFamExt_not_unit_of_mem_maximalIdeal
-- name    : GlobalTheory.CompanionTheory.Ar.Num.PreFamExt.not_unit_of_mem_maximalIdeal
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:09:22.924689+00:00
-- url     : https://prove2.me/theorems/67b3f2f7-9815-5ed3-aff8-b69ddca115c4
-- title:
--   Pre Fam Ext: not unit of mem maximal Ideal
-- statement:
--   The Pre Fam Ext construction uses the not unit of mem maximal Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ModelDescentGenericFibre.lean#L214-L262
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ModelDescentGenericFibre.lean#L214-L262

import Mathlib
import Definitions.hex_2e.hex_4d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsPreFamilyOfLatticeFamilyTwo
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_42.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeBaseChangeLargerRingHoldsStatement
import Definitions.hex_98.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TeichmullerLiftOfEmbedding
import Definitions.hex_bd.hex_80.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemSpanOverOfMem
import Definitions.hex_90.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ModelDescentGenericFibre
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.PreFamExt
open GlobalTheory.CompanionTheory.Ar.Num.LocFreeBC

theorem GlobalTheory.CompanionTheory.Ar.Num.PreFamExt.not_unit_of_mem_maximalIdeal {O' C : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Field C] [Algebra O' C] (RC : Subalgebra O' C) (v : Valuation C NNReal) (hv : ∀ c, c ∈ RC ↔ v c ≤ 1)
    {p : ℕ} (hp : v (p : C) < 1) (hp0 : (p : O') ≠ 0) (hpn : ¬ IsUnit (p : O')) {m : O'}
    (hm : m ∈ IsLocalRing.maximalIdeal O') (u : C) (hu : u ∈ RC) : u * algebraMap O' C m ≠ 1 := by sorry

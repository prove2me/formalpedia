-- Prove2me | Theorems.hex_71.hex_f7.Thm_GlobalTheory_CompanionTheory_Ar_Num_FlagPairExt_exists_frame
-- name    : GlobalTheory.CompanionTheory.Ar.Num.FlagPairExt.exists_frame
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:22:43.069029+00:00
-- url     : https://prove2.me/theorems/71f7c513-30c0-5219-9b1d-0f8b59df74b2
-- title:
--   Flag Pair Ext: exists frame
-- statement:
--   The Flag Pair Ext construction uses the exists frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ModelDescentValuationFibre.lean#L21-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ModelDescentValuationFibre.lean#L21-L77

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
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {K : Type} [Fintype K] {J : K → Type}
  {N : ℕ} {E : Type} [AddCommGroup E] [Module Ω E]

theorem GlobalTheory.CompanionTheory.Ar.Num.FlagPairExt.exists_frame (y : (Σ k, J k) → Ω) (B : ChartBundle o (segreVec y) N E)
    (w : Module.Basis (Fin N) Ω E) (b : Fin N → K → ℤ) (h : IsFlagFrame y B w b) (c : ∀ k, J k)
    (hc : segreVec y c ≠ 0) :
    ∃ u : Fin N → E, (∀ i, u i ∈ B.lat c) ∧ (∀ i j, i < j → w.repr (u i) j = 0) ∧
      (∀ i, w.repr (u i) i = ∏ k, y ⟨k, c k⟩ ^ b i k) ∧
      ∀ v ∈ B.lat c, ∃ a : Fin N → Ω, (∀ j, a j ∈ chartRing o (segreVec y) c) ∧
        v = ∑ j, a j • u j := by sorry
